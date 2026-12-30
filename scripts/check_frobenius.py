"""Exact controls for the finite Frobenius operators. Standard library only."""
from itertools import permutations

if not __debug__:
    raise SystemExit("Run without -O to keep assertions enabled")

PERMS = tuple(permutations(range(3)))
ID = (0, 1, 2)


def compose(g, h):
    return tuple(g[j] for j in h)


def inverse(g):
    return tuple(g.index(i) for i in ID)


def standard(g):
    # Columns are the images of e_0 - e_2 and e_1 - e_2.
    return [[int(g[j] == i) - int(g[2] == i) for j in range(2)] for i in range(2)]


def transpose(a):
    return [list(row) for row in zip(*a)]


def multiply(a, b):
    return [[sum(x * y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def determinant(a):
    """Fraction-free elimination with row exchanges and exact division."""
    a = [row.copy() for row in a]
    sign, prev = 1, 1
    n = len(a)
    for k in range(n - 1):
        if not a[k][k]:
            pivot = next((j for j in range(k + 1, n) if a[j][k]), None)
            if pivot is None:
                return 0
            a[k], a[pivot] = a[pivot], a[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                q, rem = divmod(a[k][k] * a[i][j] - a[i][k] * a[k][j], prev)
                assert rem == 0
                a[i][j] = q
        prev = a[k][k]
    return sign * a[-1][-1]


def pencil(a, x):
    return [[int(i == j) - x * entry for j, entry in enumerate(row)]
            for i, row in enumerate(a)]


def transfer(p, d, a, reverse):
    """Use the normalized pullback, with the Mellin variable absorbed into X."""
    cells = range(p**d)
    return [[a[u][v] * (i == p*j % len(cells) if reverse else p*i % len(cells) == j)
             for j in cells for v in range(2)] for i in cells for u in range(2)]


def check_classes():
    for g in PERMS:
        for h in PERMS:
            assert standard(compose(g, h)) == multiply(standard(g), standard(h))
        power, a = ID, standard(ID)
        for _ in range(60):
            power, a = compose(g, power), multiply(standard(g), a)
            assert a == standard(power)
            assert a[0][0] + a[1][1] == sum(i == power[i] for i in ID) - 1
    # Independent degree-three factor patterns for x^3 - 4x + 1, discriminant 229.
    for p, g, expected in [(2, (1, 0, 2), [0, 2]), (3, (1, 2, 0), [-1, -1, 2])]:
        assert 229 % p
        roots = sum((x**3 - 4*x + 1) % p == 0 for x in range(p))
        assert roots == sum(i == g[i] for i in ID)
        a = standard(ID)
        for k in range(60):
            a = multiply(standard(g), a)
            assert a[0][0] + a[1][1] == expected[k % len(expected)]
    # Neither a missing factor nor the identity represents the transposition.
    assert determinant(pencil(standard((1, 0, 2)), 2)) == -3
    assert determinant(pencil([[0, 0], [0, 0]], 2)) == 1


def check_depths():
    cases = 0
    for p in (2, 3):
        for d in range(3):
            for g in PERMS:
                for reverse in (False, True):
                    a = transpose(standard(inverse(g))) if reverse else standard(g)
                    full = transfer(p, d, a, reverse)
                    for x in (-2, -1, 0, 1, 2):
                        assert determinant(pencil(full, x)) == determinant(pencil(a, x))
                        cases += 1
    return cases


def check_dual():
    # Quartic character mod 5, encoded by exponents of i. None is an omitted prime.
    exponent = {pow(2, k, 5): k for k in range(4)}
    assert exponent.get(5 % 5) is None
    assert exponent[2] != exponent[pow(2, -1, 5)]
    for p in (2, 3, 7, 11, 13):
        for m in range(1, 61):
            assert exponent[pow(p, m, 5)] == m * exponent[p % 5] % 4
            assert exponent[pow(p, -m, 5)] == -m * exponent[p % 5] % 4


if __name__ == "__main__":
    check_classes()
    count = check_depths()
    check_dual()
    print(f"PASS Frobenius: S3 action, {count} determinant checks, cubic and quartic controls")
