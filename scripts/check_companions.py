"""Exact integer controls for Curvy.Companions. Requires Python 3.8+."""

from collections import Counter
from math import gcd, prod


def support(n):
    primes = set()
    p = 2
    while p * p <= n:
        if n % p == 0:
            primes.add(p)
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        primes.add(n)
    return primes


def strip(a, b, m):
    x = (-m * pow(b, -1, a) - 1) % a + 1
    y, rem = divmod(m + b*x, a)
    assert rem == 0 and y > 0 and 1 <= x <= a
    return x, y


def primitive(a, b, d, m, block=0):
    """Search by gcd directly. Independently check the scalar shift formula."""
    x, y = strip(a, b, m)
    u, v = strip(a, b, 1)
    scalar = v*x - u*y
    length = 4**len(support(m))
    for j in range(block*length, (block+1)*length):
        X, Y = x + j*a, y + j*b
        g = gcd(X, Y)
        assert g == gcd(scalar+j, m)
        if g != 1:
            continue
        assert a*Y - b*X == m and block*length*a < X <= (block+1)*length*a
        assert d*X % a == d*Y % b == d*(X+Y) % (a+b) == 0
        return j, X, Y
    raise AssertionError((a, b, d, m, block))


def main():
    if not __debug__:
        raise SystemExit("Run without -O to keep assertions enabled")
    assert strip(4, 5, 6) == (2, 4)
    assert primitive(4, 5, 30, 6) == (3, 14, 19)
    assert primitive(1, 1, 2, 1) == (0, 1, 2)  # Empty prime support of M.
    for n in range(1, 17):
        a, b = 2**n, 3**n
        c = a + b
        d = prod(support(a) | support(b) | support(c))
        assert d <= 6*c and 2**n * d**2 <= 72*a*b*c

    primes = [set()] + [support(n) for n in range(1, 1001)]
    shifts = Counter()
    for c in range(2, 1001):
        for a in range(1, c//2+1):
            b = c-a
            if gcd(a, b) != 1:
                continue
            d = prod(primes[a] | primes[b] | primes[c])
            m = a*b*c // d
            j, x, y = primitive(a, b, d, m)
            shifts[j] += 1
            assert d*(a*y - b*x) == c*a*b
            # Later blocks have different slopes at the same minimum gap.
            for i in (1, 2):
                k, u, v = primitive(a, b, d, m, i)
                assert x < u and u*y - x*v == (k-j)*m > 0
                j, x, y = k, u, v
            for level in (2, 3):
                _, x, y = primitive(a, b, d, level*m)
                assert d*(a*y - b*x) == level*c*a*b
            if m > 1:
                x, y = strip(a, b, m-1)
                assert any((d*x % a, d*y % b, d*(x+y) % c))
    assert shifts == {0: 101440, 1: 41691, 2: 4356, 3: 4253, 4: 185,
                      5: 164, 6: 1, 7: 5, 8: 1}, shifts
    print(f"PASS: {sum(shifts.values())} triples, three blocks at M, levels 2M and 3M")


if __name__ == "__main__":
    main()
