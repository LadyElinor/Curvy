"""Exact finite algebra controls for CCM's divided-difference quotient.

No zeta zeros, numerical eigenvalues or optional dependencies are used.
"""
from fractions import Fraction as F
from itertools import product

if not __debug__:
    raise SystemExit("Run without -O to keep assertions enabled")


def divided_difference(indices, a, b):
    """Generic scalars (Fraction or mpmath mpf); indices are distinct."""
    return [[a[i] if i == j else (b[i] - b[j]) / (i - j)
             for j in indices] for i in indices]


def perturbation(indices, xi):
    """D' = D - |D xi><eta|, with sum(xi) = 1."""
    return [[(i if i == j else 0) - i * v for j in indices]
            for i, v in zip(indices, xi)]


def matmul(a, b):
    return [[sum(x*y for x, y in zip(row, col)) for col in zip(*b)]
            for row in a]


def determinant(rows):
    a = [list(map(F, r)) for r in rows]
    s = F(1)
    for i in range(len(a)):
        p = next((j for j in range(i, len(a)) if a[j][i]), None)
        if p is None:
            return F(0)
        if p != i:
            a[i], a[p] = a[p], a[i]
            s = -s
        v = a[i][i]
        s *= v
        for j in range(i+1, len(a)):
            c = a[j][i]/v
            for k in range(i+1, len(a)):
                a[j][k] -= c*a[i][k]
            a[j][i] = 0
    return s


def shift(a, s):
    return [[v - (s if i == j else 0) for j, v in enumerate(row)]
            for i, row in enumerate(a)]


def checks():
    cases = 0
    for N, power, shape in product(range(1, 5), (1, 3, 5), (0, 1, 2)):
        J = list(range(-N, N+1))
        d = len(J)
        b = {i: F(-i**power) for i in J}
        # Positive even vector; choose diagonals so it spans the kernel.
        xi = [F(1+shape*i*i) for i in J]
        total = sum(xi)
        xi = [x/total for x in xi]
        a = {i: -sum((b[i]-b[j])/(i-j)*xi[k]
                     for k,j in enumerate(J) if i != j)/xi[l]
             for l,i in enumerate(J)}
        T = divided_difference(J, a, b)
        assert T == list(map(list, zip(*T)))
        assert all(T[i][j] == T[-1-i][-1-j] for i,j in product(range(d), repeat=2))
        assert all((J[i]-J[j])*T[i][j] == b[J[i]]-b[J[j]]
                   for i,j in product(range(d), repeat=2))
        assert matmul(T, [[x] for x in xi]) == [[0] for _ in J]
        # diag(xi) T diag(xi) is a complete-graph Laplacian:
        # negative off diagonals and zero row sums, hence rank d-1.
        lap = [[xi[i]*T[i][j]*xi[j] for j in range(d)] for i in range(d)]
        assert all(sum(row) == 0 for row in lap)
        assert all(lap[i][j] < 0 for i,j in product(range(d), repeat=2) if i != j)
        assert determinant([r[:-1] for r in lap[:-1]]) > 0
        dp = perturbation(J, xi)
        assert matmul(dp, [[x] for x in xi]) == [[0] for _ in J]
        weighted = matmul(T, dp)
        assert weighted == list(map(list, zip(*weighted)))
        assert all(weighted[i][j] == T[i][j]*J[j]+b[J[i]]
                   for i,j in product(range(d), repeat=2))
        # Quotient representative has last coordinate zero (xi[-1] != 0).
        q = [[dp[i][j]-xi[i]/xi[-1]*dp[-1][j] for j in range(d-1)]
             for i in range(d-1)]
        for s in (F(1,2), F(-3,7), F(31,11)):
            prod = F(1)
            for j in J:
                prod *= j-s
            assert determinant(shift(q,s)) == prod*sum(x/(j-s) for j,x in zip(J,xi))
        cases += 1
    print(f"PASS spectral triple exact algebra: {cases} positive quotient matrices,"
          f" {3*cases} determinant controls")


if __name__ == "__main__":
    checks()
