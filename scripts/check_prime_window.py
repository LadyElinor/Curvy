"""Exact integer and rational controls for the one-sided window model."""

from fractions import Fraction
from itertools import product
from math import ceil, factorial, floor, gcd, isqrt, prod

if not __debug__:
    raise SystemExit("Run without -O to keep assertions enabled")


def tables(limit):
    """Compare the LCM increments with an independent prime-power sieve."""
    jump = [1] * (limit + 1)
    composite = set()
    for p in range(2, limit + 1):
        if p in composite:
            continue
        composite.update(range(2 * p, limit + 1, p))
        n = p
        while n <= limit:
            jump[n] = p
            n *= p
    lcm = [1]
    for n in range(1, limit + 1):
        old = lcm[-1]
        lcm.append(old * n // gcd(old, n))
        assert old * jump[n] == lcm[n]
    return jump, lcm


def walk(p, mark, k, x):
    for _ in range(k):
        x = p * (x + mark)
    return x


def profile(p, depths, u, v, shift):
    """Count equal images directly on each finite label set."""
    counts = []
    for d, a, b, s in zip(depths, u, v, shift):
        modulus = p ** (d + 1)
        hits = sum(walk(p, a, 1, x) % modulus == walk(p, b + s, 1, x) % modulus
                   for x in range(modulus))
        assert hits % p == 0
        counts.append(hits // p)
    return prod(counts)


def vectors(p, depths):
    return product(*(range(p ** d) for d in depths))


def check_profiles():
    total = 0
    for p in (2, 3):
        for d, k in (((0, 0, 0, 0), (0, 1, 0, 2)),
                     ((1, 0, 2, 1), (1, 1, 0, 0)),
                     ((0, 1, 1, 0), (1, 0, 2, 1))):
            u, v = (5, 0, 13, 44), (2, 1, 3, 9)
            fine = tuple(a + b for a, b in zip(d, k))
            support = []
            for s in vectors(p, d):
                weight = profile(p, d, u, v, s)
                if weight:
                    support.append(s)
                    assert weight == p ** sum(d)
                mass = 0
                for j in vectors(p, k):
                    lift = tuple(x + t * p ** e for x, t, e in zip(s, j, d))
                    mass += profile(p, fine, u, v, lift)
                assert mass == weight * p ** sum(k)
                total += 1
            assert support == [tuple((a - b) % (p ** e) for a, b, e in zip(u, v, d))]
    return total


def check_splits(jump, lcm):
    count = 0
    for N in range(81):
        for m in range(N + 3):
            # The two initial points advance with the same (nonzero) mark.
            det = 1
            for n in range(1, N + 1):
                k = max(N // n - m, 0)
                a = walk(jump[n], n + 2, k, 0)
                b = walk(jump[n], n + 2, k, 1)
                assert b - a == jump[n] ** k
                det *= b - a
            complement = prod(lcm[N // j] for j in range(1, m + 1))
            assert det * complement == factorial(N)
            count += 1
    return count


def check_grid(jump, lcm):
    count = 0
    # Y = r² makes the full upper endpoint rational. Include a cell
    # consisting of just the upper endpoint and a clipped first cell.
    first_clipped = last_singleton = False
    for r in (Fraction(3), Fraction(13, 4), Fraction(7, 2), Fraction(4)):
        Y, Z = r ** 2, r ** 3
        m = 1 + isqrt(ceil(Z) - 1)
        assert (m - 1) ** 2 < Z <= m ** 2
        for N in range(floor(m * Y), floor(m * Z) + 1):
            lo = max(Y, Fraction(N, m))
            hi = min(Z, Fraction(N + 1, m))
            first_clipped |= lo > Fraction(N, m)
            last_singleton |= lo == Z
            assert Y <= lo <= hi <= Z
            for y in {lo, (lo + hi) / 2}:
                assert floor(m * y) == N
                det = 1
                for n in range(2, floor(y) + 1):
                    k = N // n - m
                    assert k >= 0
                    # Check the logarithmic bound coefficient by coefficient.
                    assert 0 <= m * (y / n - 1) - k < 1
                    det *= jump[n] ** k
                assert det * prod(lcm[N // j] for j in range(1, m + 1)) == factorial(N)
            count += 1
    assert first_clipped and last_singleton
    return count


def check_companions(jump):
    count = 0
    for c in range(2, 41):
        for a in range(1, c // 2 + 1):
            b = c - a
            if gcd(a, b) != 1:
                continue
            N = a * b * c
            rows = [n for n in range(2, N + 1) if N % n == 0 and jump[n] > 1]
            radical = prod(n for n in rows if jump[n] == n)
            M = prod(jump[n] for n in rows if jump[n] != n)
            assert radical * M == N
            # Search for a primitive witness directly, without a CRT routine.
            x = next((x for x in range(1, a * M + 1)
                      if (b * x + M) % a == 0 and gcd(x, (b * x + M) // a) == 1), None)
            assert x is not None
            y = (b * x + M) // a
            assert (radical * x) % a == (radical * y) % b == (radical * (x + y)) % c == 0
            assert Fraction(y, b) - Fraction(x, a) == Fraction(c, radical)
            u, v, w, z = 1, 0, 0, 1
            for k in range(1, 6):
                u, v, w, z = u*a + v*b, u*x + v*y, w*a + z*b, w*x + z*y
                assert u*z - v*w == M ** k
            count += 1
    return count


def check():
    jump, lcm = tables(16000)
    totals = (check_profiles(), check_splits(jump, lcm), check_grid(jump, lcm),
              check_companions(jump))
    assert totals == (112, 3483, 853, 245)
    print("PASS prime windows: %d shifts, %d factorial splits, %d cells, %d triples" % totals)


if __name__ == "__main__":
    check()
