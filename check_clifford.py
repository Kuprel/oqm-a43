# /// script
# requires-python = ">=3.11"
# dependencies = ["numpy>=2.0,<3", "stim==1.16.0"]
# ///
"""Exhaustive small witnesses and independent finite checks of the Clifford arguments."""
from fractions import Fraction
from functools import reduce
from itertools import chain, product
from operator import xor
from random import Random

import numpy as np
import stim

from check_examples import regions


def kron4(p):
    square = np.kron(p, p)
    return np.kron(square, square)


def witness():
    paulis = [np.eye(2), np.array([[0, 1], [1, 0]]), np.array([[0, -1j], [1j, 0]]),
              np.diag([1, -1])]
    test = sum(kron4(p) for p in paulis)
    assert np.array_equal(test, test.conj().T)
    assert np.array_equal(test @ test, 4 * test)
    assert np.trace(test) == 16
    # One representative of every pure two-qubit stabilizer state.
    states = {}
    for t in stim.Tableau.iter_all(2):
        key = tuple(map(str, t.to_stabilizers(canonicalize=True)))
        if key not in states:
            w = t.to_state_vector(endian="big").astype(complex)
            states[key] = w / np.linalg.norm(w)
    assert len(states) == 60
    values = []
    for w in states.values():
        m = w.reshape(2, 2)
        left = m @ m.conj().T
        # These density matrices are half-integral. Round away float32
        # normalization error, then check the identities exactly.
        assert np.allclose(2*left, np.rint(2*left))
        left = np.rint(2*left) / 2
        readout = np.trace(test @ kron4(left)) / 2
        assert readout == np.trace(left @ left)
        values.append(Fraction(float(readout.real)))
    assert values.count(Fraction(1)) == 36 and values.count(Fraction(1, 2)) == 24
    assert sum(values) / len(states) == Fraction(4, 5)


def connected(m):
    length = (4*m-1)*m

    def lower(x, y):
        return y < m or (y < length-2*m and x % (4*m) < m)

    def upper(x, y):
        return lower(length-1-x, length-1-y)

    A, C, a, c, b, dist, _ = regions(length, lower, upper)
    assert dist == m + 1 and a == c == (2*m-1)*(length-3*m-1) + length
    paths = (2*m-1)*(length-4*m)
    seen = set()
    for i, y in product(range(2*m-1), range(2*m, length-2*m)):
        first = (2*i+1)*m - 1
        row = [(x, y) for x in range(first, first+m+2)]
        assert not seen.intersection(row)
        assert not (A | C).intersection(row[1:-1])
        if row[0] in C:
            row.reverse()
        assert row[0] in A and row[-1] in C
        seen.update(row)
    assert len(seen) == paths*(m+2)
    assert paths <= a and paths <= b <= 4*c


def gate_table():
    # Only binary Pauli labels matter for ranks. There are 720 equally
    # likely unsigned actions of the 11,520 projective two-qubit Cliffords.
    table = []
    for t in stim.Tableau.iter_all(2, unsigned=True):
        xx, xz, zx, zz, _, _ = t.to_numpy()
        mat = np.block([[xx, xz], [zx, zz]])
        table.append(tuple(tuple(i for i in range(4) if mat[i, j]) for j in range(4)))
    assert len(set(table)) == 720
    return table


def rank(vectors):
    pivots = {}
    for v in vectors:
        while v:
            i = v.bit_length()
            if i not in pivots:
                pivots[i] = v
                break
            v ^= pivots[i]
    return len(pivots)


def entropy(state, keep, measured):
    """Log-rank on keep after Z measurements, via restrictions of stabilizers."""
    X, Z = state
    n = len(X)
    all_sites = set(range(n))
    assert keep.isdisjoint(measured)
    other = all_sites - keep - measured
    # A stabilizer restricting to keep must have no X on measured and
    # no support on other. Quotient by the kernel of restriction to keep.
    r0 = rank(chain(X, (Z[i] for i in all_sites - measured)))
    r1 = rank(chain((X[i] for i in all_sites - keep), (Z[i] for i in other)))
    s = len(keep) - (r0-r1)
    assert 0 <= s <= min(len(keep), len(other))
    return s


def run(state, gates):
    X, Z = state
    X, Z = X.copy(), Z.copy()
    for i, j, cols in gates:
        inputs = X[i], X[j], Z[i], Z[j]
        X[i], X[j], Z[i], Z[j] = (
            reduce(xor, (inputs[k] for k in col)) for col in cols
        )
    return X, Z


def gate_locations(w, h, depth):
    """Figure 7, cycling through both horizontal, then both vertical matchings."""
    for layer in range(depth):
        shift = layer % 2
        for x in range(w):
            for y in range(h):
                i = y*w+x
                if layer % 4 < 2:
                    if x % 2 == shift and x+1 < w:
                        yield i, i+1
                elif y % 2 == shift and y+1 < h:
                    yield i, i+w


def strip_trial(wings, gap, half, height, depth, table, rng):
    width = 2*(wings+gap+half)
    n = height*width
    mid = width//2
    E = {i for i in range(n) if mid-half <= i % width < mid}
    F = {i for i in range(n) if mid <= i % width < mid+half}
    B = {i for i in range(n) if wings <= i % width < width-wings} - E - F
    C = set(range(n)) - E - F - B
    left_half = {i for i in range(n) if i % width < mid}
    places = list(gate_locations(width, height, depth))
    # Classify gates by the backwards light cone, then resample the suffix.
    live = E | F | B
    ab, c = [], []
    for i, j in reversed(places):
        if i in live or j in live:
            live.update((i, j))
            ab.append((i, j))
        else:
            c.append((i, j))

    def sample(loc):
        return [(i, j, rng.choice(table)) for i, j in reversed(loc)]

    vacuum = [0]*n, [1 << j for j in range(n)]
    prefix = run(vacuum, sample(ab))
    q = entropy(prefix, left_half, set())
    a = entropy(prefix, E, B)-q
    b = entropy(prefix, F, B)-q
    s = entropy(prefix, E | F, B)
    assert a >= 0 and b >= 0 and a+b == s
    for _ in range(3):
        state = run(prefix, sample(c))
        assert entropy(state, E, B | C) == q
        assert entropy(state, E | F, B) == s
        assert entropy(state, E, B) == a+q
        assert entropy(state, F, B) == b+q
    r, t = 2**a, 2**b
    ratio = Fraction(r+t, r*t+1)
    assert (ratio <= Fraction(4, 5)) == (a > 0 and b > 0)
    return a, b, q


def small_state_check(table):
    # Compare the rank routine directly to all computational branches of
    # small circuits, using independent statevector simulation.
    rng = Random(99143)
    unsigned = list(stim.Tableau.iter_all(2, unsigned=True))
    vacuum = [0]*6, [1 << j for j in range(6)]
    for _ in range(24):
        stabilizer = stim.TableauSimulator()
        stabilizer.set_num_qubits(6)
        gates = []
        for a, b in gate_locations(3, 2, 7):
            i = rng.randrange(len(table))
            stabilizer.do_tableau(unsigned[i], [a, b])
            gates.append((a, b, table[i]))
        s = entropy(run(vacuum, gates), {0, 1}, {2, 3})
        amplitudes = stabilizer.state_vector(endian="big").reshape(4, 4, 4)
        for branch in amplitudes.transpose(1, 0, 2):
            if np.any(branch):
                assert np.linalg.matrix_rank(branch) == 2**s


def main():
    witness()
    for m in range(2, 9):
        connected(m)
    table = gate_table()
    small_state_check(table)
    rng = Random(143)
    # Short rectangular tests include both active and inactive bands.
    # The last two use the same square aspect ratio as the note.
    params = [(4, j % 3 + 1, 10, 8, 7) for j in range(30)]
    params += [(3, 2, 4, 4, 1), (3, 1, 4, 4, 2)] * 4
    params += [(8, 4, 4, 32, 4), (16, 8, 8, 64, 7)]
    samples = [strip_trial(*p, table, rng) for p in params]
    rng = Random(42)
    samples += [strip_trial(3, 1, 4, 4, 2, table, rng) for _ in range(24)]
    assert any(a and b for a, b, _ in samples)
    assert any(not a and not b for a, b, _ in samples)
    assert any(bool(a) != bool(b) for a, b, _ in samples)
    assert any(q for _, _, q in samples)
    print("All 60 two-qubit stabilizer states, 7 connected grids, 24 statevector checks")
    print("and 64 band circuits with 3 independent C suffixes each passed.")


if __name__ == "__main__":
    main()
