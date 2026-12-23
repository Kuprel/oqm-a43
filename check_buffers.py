# /// script
# requires-python = ">=3.11"
# dependencies = ["numpy>=2.0,<3"]
# ///
"""Independent finite checks for TwoBuffers.tex, not a simulation at its asymptotic sizes."""
from itertools import combinations, product
import numpy as np


def grow(box, n, width):
    a, b, c, e = box
    return max(0, a-n), min(width, b+n), c-n, e+n


def intersect(a, b):
    return max(a[0], b[0]) < min(a[1], b[1]) and max(a[2], b[2]) < min(a[3], b[3])


def within(a, b):
    return b[0] <= a[0] <= a[1] <= b[1] and b[2] <= a[2] <= a[3] <= b[3]


def geometry():
    count = 0
    for d, m in product(range(1, 17), [1, 2, 3, 7, 19]):
        width = 80*d*m
        first, second = [], []
        for j in range(0, width, 80*d):
            b = (j, j+40*d, -3*d, 3*d)
            first.append(grow(b, 4*d, width))
            gap = (j+40*d, j+80*d, -5*d, 5*d)
            second.append(grow(grow(gap, d, width)[:2]+gap[2:], 2*d, width))
        for layer in [first, second]:
            cones = [grow(b, d, width) for b in layer]
            assert not any(intersect(a, b) for a, b in combinations(cones, 2))
            assert all(-31*d <= a[2] < a[3] <= 31*d for a in cones)
            assert all((b-a)*(y-x) <= 700*d*d for a, b, x, y in layer)
        for j, r in enumerate(first):
            k = j*80*d
            x = grow((k, k+40*d, -3*d, 3*d), d, width)
            support = grow(x, d, width)
            src = grow((support[0], support[1], -3*d, 3*d), d, width)
            for start, stop in [(src[0], x[0]), (x[1], src[1])]:
                if start == stop:
                    continue
                residual = grow((start, stop, src[2], src[3]), d, width)
                assert within(residual, r)
                assert any(within(residual, gap) for gap in second)
                assert any(within(residual, (max(0, h+39*d), min(width, h+81*d), -5*d, 5*d))
                           for h in range(0, width, 80*d))
                count += 1
        assert (width-64*d) % 4 == 0
    print(f"80 rectangular layouts with {count} residual sets, including both physical edges.")


def random_matrix(g, n, m):
    return g.normal(size=(n, m)) + 1j*g.normal(size=(n, m))


def contraction(g):
    # On two separated boxes of local rank b, extract both sets of minors using b
    # copies, including a generic nonfactorizing choice of the remaining legs.
    from itertools import permutations
    trials = 0
    for b in (2, 3):
        perms = list(permutations(range(b)))
        signs = [(-1)**sum(i > j for r, i in enumerate(p) for j in p[r+1:]) for p in perms]
        for _ in range(8):
            x, y = [random_matrix(g, b+1, b) for _ in range(2)]
            c = random_matrix(g, b*b, b*b+1)
            a = (np.kron(x, y) @ c).reshape(b+1, b+1, -1)
            assert np.linalg.matrix_rank(a.reshape((b+1)**2, -1)) == b*b
            def wedge(arr, rows, cols):
                return sum(signs[i]*signs[j]*np.prod([arr[rows[u], cols[v], z]
                           for z, (u, v) in enumerate(zip(p, q))])
                           for i, p in enumerate(perms) for j, q in enumerate(perms))
            c0 = wedge(c.reshape(b, b, -1), range(b), range(b))
            assert abs(c0) > 1e-8
            for rows, cols in product(combinations(range(b+1), b), repeat=2):
                expected = c0*np.linalg.det(x[list(rows)])*np.linalg.det(y[list(cols)])
                got = wedge(a, rows, cols)
                assert abs(got-expected) <= 1e-9*(1+abs(expected))
                trials += 1
    print(f"{trials} simultaneous holomorphic minors at local ranks two and three.")


def swap_upper(x, n):
    return x.reshape(n, n, n, n).transpose(2, 1, 0, 3).reshape(n**4)


def encoded(g):
    # Six physical qubits in a line. The crossing entangles qubits 2,3. Qubits
    # 1 and 4 are subsequently mixed into that region. The local frames are
    # arbitrary unitaries. Logical qubits 0,5 can be entangled or separable.
    def u(n):
        return np.linalg.qr(random_matrix(g, n, n))[0]
    for _ in range(15):
        left, right, crossing = u(4), u(4), u(4)
        branch = np.kron(np.kron(np.eye(2), crossing), np.eye(2))
        mid = (np.kron(left, right) @ branch)[:, 0]
        outer = np.kron(np.kron(u(4), np.eye(4)), u(4))
        code = outer @ np.kron(np.kron(np.eye(2), mid[:, None]), np.eye(2))
        assert np.linalg.norm(code.conj().T @ code-np.eye(4)) < 1e-10
        compressed = np.stack([swap_upper(v, 8) for v in np.kron(code, code).T], axis=1)
        c = np.kron(code, code).conj().T @ compressed
        red = mid.reshape(4, 4) @ mid.reshape(4, 4).conj().T
        purity = np.trace(red @ red).real
        assert purity >= .25-1e-10
        # Recover the action with an oblique projection, for arbitrary bra
        # on the ancillary state normalized by its overlap.
        dual = random_matrix(g, 1, 16)
        dual /= (dual @ mid)[0]
        decoder = np.kron(np.kron(np.eye(2), dual), np.eye(2)) @ outer.conj().T
        assert np.allclose(decoder @ code, np.eye(4))
        t = np.stack([swap_upper(v, 2) for v in np.eye(16)], axis=1)
        assert np.linalg.norm(c-purity*t) < 1e-10
        ob = np.kron(decoder, decoder) @ compressed
        assert np.linalg.norm(ob-ob[0, 0]*t) < 1e-9*(1+abs(ob[0, 0]))
        for ent in [False, True]:
            w = random_matrix(g, 4, 1)[:, 0] if ent else np.kron(
                random_matrix(g, 2, 1)[:, 0], random_matrix(g, 2, 1)[:, 0])
            w /= np.linalg.norm(w)
            y = np.kron(w, w)
            q = ob @ y
            minors = np.outer(q, y)-np.outer(y, q)
            assert (np.linalg.norm(minors) > 1e-8) == ent
    print("15 corrected swap identities with orthogonal and oblique maps, 30 product/entangled tests.")


if __name__ == "__main__":
    rng = np.random.default_rng(432155)
    geometry()
    contraction(rng)
    encoded(rng)
