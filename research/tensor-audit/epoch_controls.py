"""Finite rank and price checks. Neither fixture assumes an arithmetic realization."""
from fractions import Fraction as F
from itertools import product


def check(condition, data):
    if not condition:
        raise ValueError(data)


def rank(vectors):
    # Binary Gaussian elimination, using one bit per coordinate.
    pivots = {}
    for x in vectors:
        while x:
            i = x.bit_length() - 1
            if i not in pivots:
                pivots[i] = x
                break
            x ^= pivots[i]
    return len(pivots)


def spans():
    cases = collisions = 0
    for x, y, z in product(range(1, 16), repeat=3):
        # Rank of (X + Y) intersect Z by direct membership and by dimensions.
        direct = int(z in (x, y, x ^ y))
        u, v, w = (a ^ (a << 1 & 15) for a in (x, y, z))
        value = rank([u, v]) + rank([w]) - rank([u, v, w])
        check(direct == value, (x, y, z))
        # Identifying the two inputs leaves every singleton rank at one.
        collisions += direct != int(z == x)
        cases += 1
    check(collisions > 0, 'collapse invisible')
    # Fixed-coordinate convergence does not imply uniform convergence.
    for size in range(2, 65):
        error = [rank([1, 2 if j == size else 1]) - 1 for j in range(1, size + 1)]
        check(sum(error[:-1]) == 0 and max(error) == 1, size)
    print(cases, 'binary rank comparisons,', collisions, 'detected collapses, 63 moving tests')


def triangle(d, e, m, t, k):
    # Union of two strips plus the first k complementary cells in row order.
    cells = set(product(range(d), range(e)))
    strips = {(i, j) for i, j in cells if i < t or j < m}
    return len(strips.union(sorted(cells - strips)[:k]))


def prices():
    trials = triangles = 0
    mutants = dict(rank=0, width=0, history=0, gauge=0, sign=0)
    for m, t, k in product(range(1, 5), range(1, 4), range(6)):
        excesses = []
        for d, e in product(range(t+1, t+7), range(m+1, m+7)):
            number = triangle(d, e, m, t, k)
            extra = number - d*m - t*(e-m)
            check(extra == min(k, (d-t)*(e-m)), (d, e, m, t, k))
            excesses.append(extra)
            triangles += 1
        cap = max(excesses)
        check(cap == k, (m, t, k))
        for w, q, b, r in product(range(m+1, m+5), range(m+1, m+7),
                                   (F(0), F(1, 2), F(1), F(2)), (F(1, 2), F(1), F(3))):
            if q-b <= m:
                continue
            height = r * F((w-m)*t + k, w)
            gauge = ((q-b-m)*t + k) / q
            check(w*height/r - (w-m)*t == q*gauge - (q-b-m)*t == cap, (w, q, b, r))
            mutants['rank'] += w*height - (w-m)*t != cap
            mutants['width'] += height/r - (w-m)*t != cap
            mutants['history'] += q*gauge - (q-m)*t != cap
            mutants['gauge'] += (q-b)*gauge - (q-b-m)*t != cap
            mutants['sign'] += q*gauge + (q-b-m)*t != cap
            trials += 1
    check(all(mutants.values()), mutants)
    # A single narrow rectangle can miss part of the supremum.
    check(triangle(2, 2, 1, 1, 5) - 3 == 1 < 5, 'one rectangle')
    # Equal singleton and narrow counts do not determine all rectangles.
    same = different = 0
    for i, j in product(range(1, 6), repeat=2):
        check(triangle(2, 2, 1, 1, i) == triangle(2, 2, 1, 1, j), 'narrow')
        a = triangle(4, 4, 1, 1, i)
        b = triangle(4, 4, 1, 1, j)
        check((a == b) == (i == j), 'wide')
        same += a == b
        different += a != b
    print(same, 'matching and', different, 'conflicting wide pairs with equal narrow counts')
    print(triangles, 'triangle counts,', trials, 'price comparisons, mutant failures', mutants)


if __name__ == '__main__':
    spans()
    prices()
