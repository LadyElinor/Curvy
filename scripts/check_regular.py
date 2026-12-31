"""Exact regular-action control using permutation matrices and inertia orbits."""
from itertools import permutations
from math import prod
import sys

if not __debug__:
    sys.exit("Run without -O to keep assertions enabled")

G = list(permutations(range(3)))


def compose(g, h):
    return tuple(g[i] for i in h)


def sign(g):
    return (-1)**sum(x > y for j, y in enumerate(g) for x in g[:j])


def mul(a, b):
    return [[sum(x*y for x, y in zip(r, c, strict=True)) for c in zip(*b)] for r in a]


def det(a):
    return sum(sign(p)*prod(a[i][j] for i, j in enumerate(p))
               for p in permutations(range(len(a))))


def pencil(a, x):
    return det([[int(i == j)-x*t for j, t in enumerate(r)] for i, r in enumerate(a)])


def perm_matrix(images):
    return [[int(i == j) for j in images] for i in range(len(images))]


def standard(g):
    # Transport the two differences as three-vectors, then drop the last row.
    a = mul(perm_matrix(g), [[1, 0], [0, 1], [-1, -1]])
    assert all(sum(c) == 0 for c in zip(*a))
    return a[:2]


def column(g):
    (a, b), (c, d) = standard(g)
    return [1, sign(g), a, c, b, d]


def block(g):
    a = standard(g)
    out = [[0]*6 for _ in range(6)]
    out[0][0], out[1][1] = 1, sign(g)
    for k in (2, 4):
        for i in range(2):
            out[k+i][k:k+2] = a[i]
    return out


def check():
    transform = list(map(list, zip(*(column(g) for g in G))))
    volume = det(transform)
    assert volume != 0
    swapped, lost, extra = 0, 0, 0
    for g in G:
        left = [G.index(compose(g, h)) for h in G]
        action = perm_matrix(left)
        target = mul(block(g), transform)
        assert mul(transform, action) == target
        # Right multiplication has the same local determinant but fails this map.
        wrong = perm_matrix([G.index(compose(h, g)) for h in G])
        swapped += mul(transform, wrong) != target
        for x in range(-3, 4):
            value = pencil(action, x)
            assert pencil(wrong, x) == value
            single = (1-x)*(1-x*sign(g))*pencil(standard(g), x)
            assert value == single*pencil(standard(g), x)
            lost += value != single
        if sign(g) == -1:
            # The invariant basis consists of orbit sums. Both lifts fix it.
            orbits = sorted({tuple(sorted((i, j))) for i, j in enumerate(left)})
            assert len(orbits) == 3 and all(len(set(o)) == 2 for o in orbits)
            sums = [[int(i in o) for o in orbits] for i in range(6)]
            assert mul(action, sums) == sums
            fixed = mul(transform, sums)
            assert fixed[1] == [0]*3
            assert fixed[0] == [2]*3
            assert mul(block(g), fixed) == fixed
            if g == (1, 0, 2):
                assert fixed[2] == fixed[3] and fixed[4] == fixed[5]
                assert det([fixed[i] for i in (0, 2, 4)]) != 0
            for lift in (list(range(6)), left):
                induced = [orbits.index(tuple(sorted(lift[i] for i in o))) for o in orbits]
                for x in range(-3, 4):
                    value = pencil(perm_matrix(induced), x)
                    assert value == (1-x)**3
                    extra += value != (1+x)*(1-x)**3
    assert swapped == 5 and lost > 0 and extra > 0
    print(f"PASS regular: det(T)={volume}, 6 actions, 3 inertia groups, 2 lifts each, "
          f"7 evaluations per pencil. Mutants detected: right action {swapped}, "
          f"missing copy {lost}, extra sign {extra}")


if __name__ == "__main__":
    check()
