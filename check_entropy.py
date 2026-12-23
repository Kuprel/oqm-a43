# /// script
# requires-python = ">=3.9"
# dependencies = []
# ///
"""Finite checks for the first version of StripEntropy.tex, which used a signed sum over
interfaces. The current proof is checked in Lean. All arithmetic is exact."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from random import Random


def interfaces(w, h):
    """Check signs, forced colors and free-tile recombination on every coloring."""
    from functools import lru_cache
    sites = list(product(range(w), range(h+2)))
    free = [p for p in sites if p[1] not in (0, h+1)]
    triangles = []
    for x, y in product(range(w-1), range(h+1)):
        a, b, c, d = (x, y), (x+1, y), (x+1, y+1), (x, y+1)
        triangles.extend([(a, b, c), (a, c, d)])

    @lru_cache(None)
    def mid(edge):
        return tuple(sum(x) for x in zip(*edge))

    def oriented(tri, colors):
        cuts = [tuple(sorted(e)) for e in combinations(tri, 2) if colors[e[0]] != colors[e[1]]]
        if not cuts:
            return None
        a, b = cuts
        x, y = mid(a)
        z, t = mid(b)
        u, v = next(p for p in tri if colors[p])
        cross = (z-x)*(2*v-y)-(t-y)*(2*u-x)
        assert cross
        return (a, b) if cross > 0 else (b, a)

    paths = {}
    hits = defaultdict(int)
    for bits in product([0, 1], repeat=len(free)):
        colors = {p: int(p[1] == h+1) for p in sites}
        colors.update(zip(free, bits))
        links = dict(pair for tri in triangles if (pair := oriented(tri, colors)))
        total = 0
        for edge in set(links)-set(links.values()):
            path = [edge]
            while path[-1] in links:
                path.append(links[path[-1]])
            dx = mid(path[-1])[0] - mid(edge)[0]
            if not dx:
                continue
            assert abs(dx) == 2*(w-1) and len(path) >= w-1
            total += 1 if dx > 0 else -1
            tag = tuple(path)
            forced = {p: colors[p] for e in path for p in e if p in free}
            assert paths.setdefault(tag, forced) == forced
            hits[tag] += 1
        assert total == 1
    for path, forced in paths.items():
        assert hits[path] == 2**(len(free)-len(forced))
    return 2**len(free), len(paths)


def grid(w, h, depth):
    """Generate a reversed periodic pattern with singleton idle operations."""
    layers = []
    for k in reversed(range(depth)):
        step = 1 if k % 4 < 2 else w
        size = w if step == 1 else h
        pairs = [(i, i+step) for i in range(w*h)
                 if i//step % size % 2 == k % 2 and i//step % size < size-1]
        used = {i for e in pairs for i in e}
        layers.append(pairs + [(i,) for i in range(w*h) if i not in used])
    return layers


def cap(kinds):
    # h = measured, s = kept, i = traced. Keys are bitmasks of swaps.
    terms = {0: F(1)}
    for i, c in enumerate(kinds):
        weights = {'h': (F(2, 3), F(2, 3)), 's': (0, 1), 'i': (1, 0)}[c]
        terms = {a | b << i: v*f for a, v in terms.items() for b, f in enumerate(weights) if f}
    return terms


def update(table, pair, pauli=False):
    if len(pair) == 1:
        return table
    mask = sum(1 << i for i in pair)
    new = defaultdict(F)
    for a, val in table.items():
        if not a & mask or (not pauli and a & mask == mask):
            new[a] += val
        elif pauli:
            # Aggregate 15 paired Paulis by their nonidentity locations.
            for i in pair:
                new[(a & ~mask) | 1 << i] += val/5
            new[a | mask] += 3*val/5
        else:
            new[a & ~mask] += 2*val/5
            new[a | mask] += 2*val/5
    return new


def expand_pauli(table):
    paired = defaultdict(F)
    for a, val in table.items():
        sub = a
        while True:
            paired[sub] += val * 3**bin(sub).count("1") / 2**bin(a).count("1")
            if not sub:
                break
            sub = (sub-1) & a
    return paired


def restrict(table, regions):
    return {a: v for a, v in table.items() if all(a & b for b in regions)}


def checkpoints(rng, count):
    for j in range(count):
        n = 6
        kinds = ''.join(rng.choice('hsi') for _ in range(n))
        sw = cap(kinds)
        unrestricted = expand_pauli(sw)
        constraints = [rng.randrange(1, 2**n) for _ in range(2)]
        actual = restrict(unrestricted, constraints)
        bound = restrict(sw, constraints)
        for layer in grid(3, 2, 6+j % 4):
            for edge in layer:
                sw = update(sw, edge)
                bound = update(bound, edge)
                actual = update(actual, edge, True)
                unrestricted = update(unrestricted, edge, True)
                mask = sum(1 << i for i in edge)
                constraints = [b | mask if b & mask else b for b in constraints]
            bound = restrict(bound, constraints)
            upper = expand_pauli(bound)
            assert expand_pauli(sw) == unrestricted
            assert all(v <= upper[a] for a, v in actual.items())
            assert sum(bound.values()) <= sum(sw.values())


def rollback(rng, count):
    """Check the exponential version of (2) and the causal-distance estimate."""
    n, w = 6, 3
    dist = lambda x, y: abs(x % w - y % w) + abs(x//w - y//w)
    edges = [e for e in combinations(range(n), 2) if dist(*e) == 1]
    total = 0
    for trial in range(count):
        layers = grid(w, 2, rng.randrange(6, 21))
        pending = [set() for _ in range(n)]
        ops = {}
        parents = {}
        # A random order ideal, including partial last layers.
        for t, layer in enumerate(layers, 1):
            for e in layer:
                parents[t, e] = set().union(*(pending[i] for i in e))
                for i in e:
                    pending[i] = {(t, e)}
                if parents[t, e] <= ops.keys() and (t <= 4 or rng.random() < .89):
                    ops[t, e] = e

        def height(keep):
            return [sum(i in edge for _, edge in keep) for i in range(n)]

        kinds = ''.join(rng.choice('hsi') for _ in range(n))

        def evolve(keep):
            tab = cap(kinds)
            for op in ops:
                if op in keep:
                    tab = update(tab, ops[op])
            return tab

        tau, result = height(ops), evolve(ops)
        assert max(result.values()) <= 1
        for j in sorted(set(tau)):
            selected = [(a, b) for a, b in edges if min(tau[a], tau[b]) == j]
            if not selected or j < 4:
                continue
            roots = {max(op for op in ops if op[1] == e) for e in selected}
            keep = set()
            for op in ops:
                if op not in roots and parents[op] <= keep:
                    keep.add(op)
            changed = height(keep)
            for i in range(n):
                if changed[i] < tau[i]:
                    assert changed[i] >= j-5+min(dist(i, z) for z in range(n) if tau[z] == j)
            # At least ceil(m_j/4) mismatched updates are required.
            cost = F(0)
            for a, val in result.items():
                m = sum(((a >> x) ^ (a >> y)) & 1 for x, y in selected)
                cost += F(5, 4)**((m+3)//4)*val
            assert cost <= sum(evolve(keep).values())
            total += 1
    return total


def direct_readout(rng, count):
    """Five qubits ordered from low bit to high bit as exterior A, patch A,
    B0, B1, traced C. Compare the actual filtered output matrices with the
    paired-Pauli formula. The outside A qubit is entangled with the patch.
    All complex arithmetic is on small Gaussian integers, exactly represented.
    """
    bras = (
        ((1, 0), (0, 1), 1),     # Z
        ((1, 1), (1, -1), 2),    # X, squared row norm 2
        ((1, -1j), (1, 1j), 2),  # Y
    )

    def amplitudes(v, b0, b1, z):
        return [sum(v[a + 4*i + 8*j + 16*c]*b0[z & 1][i]*b1[z >> 1][j]
                    for i in range(2) for j in range(2))
                for c in range(2) for a in range(4)]

    def filtered_hs(v, b0, b1):
        y = [amplitudes(v, b0, b1, z) for z in range(4)]
        gram = [[[sum(s[a + 4*c]*s[b + 4*c].conjugate() for c in range(2))
                  for b in range(4)] for a in range(4)] for s in y]
        # Apply id-D on B0 and then id-D on the joint patch A and B1.
        def twice_first(z, i, j):
            return gram[z][i][j] - gram[z ^ 1][i][j]

        norm = 0
        for z, i, j in product(range(4), repeat=3):
            x = 4*twice_first(z, i, j)
            if i//2 == j//2:
                x -= sum(twice_first(r, i % 2 + 2*a, j % 2 + 2*a)
                         for r in (z, z ^ 2) for a in (0, 1))
            norm += int((x*x.conjugate()).real)
        return F(4*norm, (8*b0[2]*b1[2])**2)

    for _ in range(count):
        v = [rng.randint(-3, 3) + 1j*rng.randint(-3, 3) for _ in range(32)]
        assert v[0]*v[3] != v[1]*v[2] or v[0]*v[5] != v[1]*v[4]
        raw = sum(filtered_hs(v, g, h) for g, h in product(bras, repeat=2))/9
        # X^p Z^q on the first four qubits, phases disappear in the square.
        exact = F(0)
        for p, q in product(range(16), repeat=2):
            loc = p | q
            if not loc & 4 or not loc & (2 | 8):
                continue
            value = sum(v[i ^ p].conjugate()*v[i]*(-1)**(bin(i & q).count("1"))
                        for i in range(32))
            exact += F(int((value*value.conjugate()).real), 4 * 3**(bin(loc & 12).count("1")))
        assert raw == exact


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    rng = Random(431812)
    ns, npaths = interfaces(4, 3)
    print(f'Signed interfaces passed for all {ns} colorings and {npaths} oriented paths.')
    checkpoints(rng, 64)
    print('Paired Pauli propagation and swap domination passed on 64 restricted tests.')
    print(f'All {rollback(rng, 120)} frontier removals passed with exact rational weights.')
    direct_readout(rng, 40)
    print('All 40 entangled inputs matched the filtered readout for the nine product bases.')
