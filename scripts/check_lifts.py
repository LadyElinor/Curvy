"""Exact two-slot tests on polynomials in one bracket X with theta(X)^2 = p.

Use pi^2 = p, s = pi^m and T = X^j. The two coordinates of the
input are polynomials with coefficients integral at p. The value at
slot k uses X -> X^(p^k), but the lifted flag stays constant.
"""

from fractions import Fraction as Q
from math import inf

if not __debug__:
    raise SystemExit("Run without -O to keep assertions enabled")


def order(p, x):
    if not x:
        return inf
    a, b = abs(x.numerator), x.denominator
    v = 0
    while a % p == 0:
        a //= p
        v += 1
    while b % p == 0:
        b //= p
        v -= 1
    return Q(v)


def mono(n, c=1):
    return {n: Q(c)}


def add(f, g):
    h = f.copy()
    for i, a in g.items():
        h[i] = h.get(i, 0) + a
    return {i: a for i, a in h.items() if a}


def mul(f, g):
    h = {}
    for i, a in f.items():
        h = add(h, {i + j: a*b for j, b in g.items()})
    return h


def row(p, m, j, q, column):
    """Value and coefficient in Q(pi), returned as valuations.

    A monomial X^n contributes pi^(qn) and -qn*pi^(qn)/(2p).
    The external factor s acts on both layers with derivative zero.
    """
    value, coeff = [Q(0), Q(0)], [Q(0), Q(0)]
    for f, shift, flag in ((column[0], j, 0), (column[1], -j, m)):
        for i, a in f.items():
            assert i >= 0 and order(p, a) >= 0
            n = q*(i + shift)
            e, parity = divmod(n + flag, 2)
            z = a * Q(p)**e
            value[parity] += z
            coeff[parity] -= z * Q(n, 2*p)

    def valuation(z):
        return min(order(p, z[0]), order(p, z[1]) + Q(1, 2))

    return valuation(value), valuation(coeff)


def test(p, m, j):
    xi = {0: Q(p), 2: Q(-1)}
    gap = m - 2*j
    d = Q(m, 2) + order(p, Q(m, 2*p))
    # At m=0 the derivative vanishes. Any finite floor is then valid.
    floor = d if m else Q(2)
    lower = min(j, floor)
    first = row(p, m, j, 1, (mono(0), {}))[0]
    seconds = [row(p, m, j, 1, w) for w in
               ((xi, {}), (mono(gap, -1), mono(0)))]
    assert all(u == inf for u, _ in seconds)
    assert first == Q(j, 2)
    assert first + min(v for _, v in seconds) == lower

    # Force the first two readings to vanish. The constant term in Y
    # is chosen by reducing pi^(gap+e) using pi^2=p.
    e = max(0, 2*j - 2*floor)
    assert int(e) == e
    e = int(e)
    a, b = divmod(gap + e, 2)
    y0 = mono(b, -Q(m, 2*p) * p**a)
    upper = {p: [], p*p: []}
    for l, n in ((0, 0), (1, 0), (0, -1), (2, 3), (-1, 2)):
        y = add(y0, mul(xi, mono(1, l)))
        v = add(mono(e), mul(xi, mono(0, n)))
        u = add(mul(mono(gap, -1), v), mul(xi, y))
        assert row(p, m, j, 1, (u, v)) == (inf, inf)
        for q, values in upper.items():
            f, _ = row(p, m, j, q, (u, v))
            c, half = Q(m, 2), Q(j, 2)
            target = min(half + c/q, half + floor + Q(1, q),
                         3*half + Q(2, q), floor - half + (c+1)/q)
            assert lower + f/q >= target
            values.append(f)

    if j == 0:
        # A fresh input may be used for the last reading. Kill the lower
        # pair by xi^2 and the upper value by the extra polynomial factor.
        z = mul(mul(xi, xi), {2: Q(1), 0: Q(-p**p)})
        last = []
        for v in ((z, {}), ({}, z)):
            assert row(p, m, j, 1, v) == (inf, inf)
            f, g = row(p, m, j, p, v)
            assert f == inf and g != inf
            last.append(g)
        target = min(0, (Q(2) + (p+1)*min(0, floor))/p)
        assert lower + (min(upper[p]) + min(last))/p >= target
    return sum(f != inf for values in upper.values() for f in values)


def main():
    count = doubles = finite = 0
    for p in (2, 3, 5, 7):
        for m in range(13):
            for j in range(m//2 + 1):
                finite += test(p, m, j)
                count += 1
                doubles += int(j == 0)
    assert (count, finite, doubles) == (196, 1927, 52)
    print(f"PASS lifts: {count} isolated maxima, {finite}/{10*count} finite "
          f"upper readings, {doubles} double tests")


if __name__ == "__main__":
    main()
