# /// script
# requires-python = ">=3.11"
# dependencies = ["numpy>=2.0,<3"]
# ///
"""Independent finite checks for the three geometries and the matrix estimates."""

from collections import deque
from itertools import product

import numpy as np


def regions(side, a, c):
    sites = set(product(range(side), repeat=2))
    A, C = ({v for v in sites if pred(*v)} for pred in (a, c))
    assert A.isdisjoint(C)
    B = sites - A - C

    def neighbors(v):
        x, y = v
        return {(x + 1, y), (x - 1, y), (x, y + 1), (x, y - 1)} & sites

    def face(P, Q):
        return {v for v in P if neighbors(v) & Q}

    for region in (A, B, C):
        start = next(iter(region))
        seen, queue = {start}, deque([start])
        while queue:
            more = (neighbors(queue.popleft()) & region) - seen
            seen.update(more)
            queue.extend(more)
        assert seen == region

    # A simultaneous breadth-first search finds the shortest A-to-C path.
    seen, front, dist = set(A), set(A), 0
    while not front & C:
        front = {w for v in front for w in neighbors(v) if w not in seen}
        assert front
        seen.update(front)
        dist += 1
    assert dist > 1
    return A, C, len(face(A, B)), len(face(C, B)), len(face(B, C)), dist, face


def comb(m):
    L = 2*m*m
    box = set(product(range(2*m), repeat=2))
    A, C, a, c, b, dist, face = regions(
        L, lambda x, y: (x, y) in box and (y == 0 or x % 2 == 0),
        lambda x, y: y >= m*m,
    )
    assert A <= box and not C & box
    assert a == b == c == L and dist == (m-1)**2
    assert len(face(box, set(product(range(L), repeat=2)) - box)) == 4*m-1


def wide(m):
    L = 6*m*m

    def teeth(x, y):
        return y < m*m or (y < 2*m*m and (x // m) % 2 == 0)

    A, C, a, c, b, dist, _ = regions(L, teeth, lambda x, y: teeth(x, L-1-y))
    assert a == c and a >= 3*m**3 and 4*b >= a
    assert 4*len(A) == 4*len(C) == L*L
    assert dist == 2*m*m+1


def squares(m):
    q = m*m
    A, C, a, c, b, dist, _ = regions(
        2*q, lambda x, y: max(x, y) < m, lambda x, y: min(x, y) >= q,
    )
    assert a == 2*m-1 and c == 2*q-1 and b >= a and dist == 2*(q-m+1)
    used = set()
    for i in range(m):
        turn = q+m-1-i
        path = ([(i, y) for y in range(m-1, turn+1)] +
                [(x, turn) for x in range(i+1, q+1)])
        paths = [path]
        if i < m-1:
            paths.append([(y, x) for x, y in path])
        for walk in paths:
            assert walk[0] in A and walk[-1] in C
            assert not used.intersection(walk)
            assert all(abs(x-u)+abs(y-v) == 1 for (x, y), (u, v) in zip(walk, walk[1:]))
            used.update(walk)
    assert len(A & used) == 2*m-1


def matrices():
    rng = np.random.default_rng(143)

    def haar(n):
        z = rng.normal(size=(n, n)) + 1j*rng.normal(size=(n, n))
        q, r = np.linalg.qr(z)
        return q * np.sign(r.diagonal())

    def op(T):
        return np.linalg.norm(T, ord=2)

    def apply(W, T):
        # Two-qubit action in the first bit on each side of the matrix.
        return np.einsum('abij,ikjl->akbl', W.reshape(2, 2, 2, 2),
                         T.reshape(2, T.shape[0]//2, 2, T.shape[1]//2)).reshape(T.shape)

    # One crossing SWAP on two local Bell pairs saturates the factor of four.
    bell = np.eye(2).ravel() / np.sqrt(2)
    state = np.outer(bell, np.kron(bell, [1., 0.]))
    swap = np.eye(4)[[0, 2, 1, 3]]
    assert np.linalg.matrix_rank(state) == 1
    assert np.linalg.matrix_rank(apply(swap, state)) == 4

    b, c, d = 2, 1., 3
    radius = 1 - 2**(-c/(4*d))
    def branch_test(T, threshold):
        # Two B bits label four blocks. Three C bits remain unmeasured.
        blocks = [T[:, j:j+8] for j in range(0, 32, 8)]
        probs = np.array([np.linalg.norm(M)**2 for M in blocks])
        assert abs(probs.sum()-1) < 1e-12
        gram = sum(M @ M.conj().T for M in blocks)
        assert np.allclose(gram, T @ T.conj().T)
        assert op(T)**2 <= sum(op(M)**2 for M in blocks) + 1e-12
        fail = sum(p for p, M in zip(probs, blocks) if op(M)**2 > p*2**(-threshold))
        assert fail + 1e-12 >= op(T)**2 - 2**(-threshold)
        return fail

    # A normalized example with a product block, a rare maximally
    # entangled block and two zero-weight outcomes.
    mixed = np.zeros((8, 32), dtype=complex)
    mixed[0, 0] = np.sqrt(.99)
    mixed[:, 8:16] = np.sqrt(.01/8)*np.eye(8)
    assert abs(branch_test(mixed, 2) - .99) < 1e-12
    for _ in range(40):
        T = np.zeros((8, 32), dtype=complex)
        T[0, 0] = 1
        for _ in range(b*d):
            T = haar(8) @ T @ haar(32)
            V = haar(4)
            W = (V * np.exp(1j*rng.uniform(-radius/16, radius/16, 4))) @ V.conj().T
            assert np.abs(W - np.eye(4)).sum() < radius
            S = apply(W, T)
            assert op(S) >= (1-radius)*op(T) - 1e-12
            T = S
        assert branch_test(T, c*b) + 1e-12 >= 0.5 * 2**(-c*b/2)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable all assertions")
    for m in range(3, 11):
        comb(m)
    for m in range(2, 7):
        wide(m)
    for m in range(2, 11):
        squares(m)
    matrices()
    print("22 grids, 9 path families, a SWAP, mixed branches and 40 matrix trials passed.")
