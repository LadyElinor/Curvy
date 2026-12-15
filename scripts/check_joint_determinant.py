"""Exact joint determinants on six small rings. No symbolic algebra dependency."""

from collections import defaultdict
from itertools import product

from check_return_classes import local_readout, rows

if not __debug__:
    raise SystemExit("Run without -O to keep assertions enabled")


def determinant(forward, backward):
    """Leibniz expansion by occupied columns, retaining every bidegree."""
    n = len(forward)
    states = {0: {(0, 0): 1}}
    for i in range(n):
        # Several terms may occupy the same matrix entry.
        terms = [(i, 0, 0, 1), (forward[i], 1, 0, -1)]
        terms.extend((j, 0, 1, -1) for j in range(n) if backward[j] == i)
        following = defaultdict(lambda: defaultdict(int))
        for mask, coeffs in states.items():
            for j, dx, dy, scale in terms:
                if mask & (1 << j):
                    continue
                # New inversions come from the previously used columns above j.
                sign = -1 if bin(mask >> (j + 1)).count("1") % 2 else 1
                target = following[mask | (1 << j)]
                for (x, y), c in coeffs.items():
                    target[x + dx, y + dy] += sign * scale * c
        states = following
    return {k: c for k, c in states[(1 << n) - 1].items() if c}


def check():
    pairs = 0
    axes = {(0, 0): 1, (1, 0): -1, (0, 1): -1}
    separate = {**axes, (1, 1): 1}
    for p, d in ((2, 0), (2, 1), (2, 2), (3, 0), (3, 1), (5, 0)):
        n = p ** (d + 1)
        images = [rows(p, n, u) for u in range(n)]
        polys = {(u, v): determinant(images[u], images[v])
                 for u, v in product(range(n), repeat=2)}
        for (u, v), f in polys.items():
            assert {k: c for k, c in f.items() if 0 in k} == axes
            assert f == polys[0, (v - u) % n]
            assert f == {(y, x): c for (x, y), c in polys[v, u].items()}
            hit = local_readout(p, n, u, v)
            assert 1 - f.get((1, 1), 0) == p * hit
            if u == v:
                assert 1 - separate[1, 1] == 0 < p * hit
            if d == 0:
                assert f == {**axes, (1, 1): 1 - p}
            pairs += 1
        if (p, d) == (2, 2):
            table = [(polys[0, v][1, 1], local_readout(p, n, 0, v), polys[0, v][2, 2])
                     for v in range(4)]
            assert table == [(-7, 4, 12), (1, 0, 4), (1, 0, -4), (1, 0, 4)]
    assert pairs == 199
    print(f"PASS joint determinant: {pairs} ordered pairs on six rings, including eight-row table")


if __name__ == "__main__":
    check()
