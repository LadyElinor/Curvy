"""Check LCM recurrences and enclose the prime-only condition on a finite block.

The optional block calculation uses integer arithmetic throughout the
comparison. Its sieve needs about floor(R^(3/2))^3 bytes for start R.
"""

import argparse
from fractions import Fraction
from math import factorial, gcd, isqrt, prod

if not __debug__:
    raise SystemExit("Run without -O to keep assertions enabled")


SCALE = 1 << 72


def ceil_div(a, b):
    return -(-a // b)


def series(a, b, terms=22):
    """Enclose SCALE * log((1+t)/(1-t)) for 0 <= t = a/b <= 1/3."""
    assert 0 <= 3 * a <= b and b > 0
    lo = hi = 0
    v, w = (SCALE * a) // b, ceil_div(SCALE * a, b)
    a2, b2 = a * a, b * b
    for i in range(terms):
        lo += v // (2 * i + 1)
        hi += ceil_div(w, 2 * i + 1)
        v = (v * a2) // b2
        w = ceil_div(w * a2, b2)
    # The remaining positive terms are bounded by
    # 2 * t^(2k+1) / ((2k+1) * (1-t^2)), with 1/(1-t^2) <= 9/8.
    return 2 * lo, 2 * hi + ceil_div(9 * w, 4 * (2 * terms + 1))


LOG_TWO = series(1, 3)


def log_bounds(n):
    assert n >= 1
    e = n.bit_length() - 1
    base = 1 << e
    lo, hi = series(n - base, n + base)
    return lo + e * LOG_TWO[0], hi + e * LOG_TWO[1]


def primes_up_to(top):
    flags = bytearray([1]) * (top + 1)
    flags[:2] = bytes(2)
    for p in range(2, isqrt(top) + 1):
        if flags[p]:
            flags[p*p::p] = bytes((top - p*p) // p + 1)
    i = flags.find(1)
    while i != -1:
        yield i
        i = flags.find(1, i + 1)


def check_jumps(limit=80):
    """Compare both sides of the update with direct LCM and factorial tables."""
    lcm = [1]
    for n in range(1, limit + 1):
        lcm.append(n * lcm[-1] // gcd(n, lcm[-1]))
    jump = [1] + [lcm[n] // lcm[n-1] for n in range(1, limit + 1)]
    powers = {}
    for p in primes_up_to(limit):
        n, k = p, 1
        while n <= limit:
            powers[n] = p, k
            n, k = n*p, k+1
    total = 0
    for n in range(1, limit + 1):
        assert jump[n] == powers.get(n, (1, 0))[0]
        js = [j for j in range(1, n+1) if n % j == 0]
        old = new = 1
        for m in range(n + 3):
            if m:
                old *= lcm[(n-1)//m]
                new *= lcm[n//m]
            inc = prod(jump[n//j] for j in js if j <= m)
            out = prod(jump[n//j] for j in js if j > m)
            assert inc * out == n and new == old * inc
            a, r = divmod(factorial(n-1), old)
            b, s = divmod(factorial(n), new)
            assert r == s == 0 and b == a * out
            if n in powers:
                p, k = powers[n]
                assert inc == p ** sum(p**i <= m for i in range(k))
            total += 1
    return total


def layer_tables(points):
    """Enclose theta and psi-theta at the requested integer cutoffs."""
    top = max(points)
    repeats = []
    theta, extra = {}, {}
    lo = hi = 0
    primes = primes_up_to(top)
    p = next(primes, None)
    for end in sorted(points):
        while p is not None and p <= end:
            a, b = log_bounds(p)
            lo, hi = lo + a, hi + b
            power = p*p
            while power <= top:
                repeats.append((power, a, b))
                power *= p
            p = next(primes, None)
        theta[end] = (lo, hi)
    repeats.sort()
    lo = hi = k = 0
    for end in sorted(points):
        while k < len(repeats) and repeats[k][0] <= end:
            _, a, b = repeats[k]
            lo, hi, k = lo + a, hi + b, k + 1
        extra[end] = (lo, hi)
    return theta, extra


def enclosures(first, last):
    """Yield n and bounds for the prime deficit, repeats and squares, divided by n²."""
    points = {n**3 // j for n in range(first, last+1) for j in range(1, n+1)}
    points |= {isqrt(x) for x in points}
    theta, extra = layer_tables(points)
    harmonic = sum((Fraction(1, j) for j in range(1, first)), Fraction(0))
    for n in range(first, last+1):
        harmonic += Fraction(1, n)
        cuts = [n**3 // j for j in range(1, n+1)]
        squares = [isqrt(x) for x in cuts]

        def bounds(table, indices):
            return tuple(Fraction(sum(table[x][i] for x in indices), SCALE * n*n)
                         for i in (0, 1))

        low, high = bounds(theta, cuts)
        deficit = n * harmonic - high, n * harmonic - low
        yield n, deficit, bounds(extra, cuts), bounds(theta, squares)


def within(x, n, epsilon):
    """Compare a rational x to n^(p/q) without floating-point powers."""
    if x <= 0:
        return True
    p, q = epsilon.numerator, epsilon.denominator
    return x.numerator**q <= n**p * x.denominator**q


def verdict(interval, n, epsilon):
    lo, hi = interval
    assert lo <= hi
    if within(hi, n, epsilon):
        return "holds"
    if not within(lo, n, epsilon):
        return "violated"
    return "unresolved"


def display(interval):
    """Outward rounding for display only, also for negative endpoints."""
    lo, hi = interval
    places = 10**6
    a = lo.numerator * places // lo.denominator
    b = ceil_div(hi.numerator * places, hi.denominator)

    def fmt(z):
        return ("-" if z < 0 else "") + "%d.%06d" % divmod(abs(z), places)

    return "[" + fmt(a) + ", " + fmt(b) + "]"


def report(start, epsilon):
    last = isqrt(start**3)
    counts = {"holds": 0, "violated": 0, "unresolved": 0}
    first_issue = None
    for n, deficit, extra, squares in enclosures(start, last):
        status = verdict(deficit, n, epsilon)
        counts[status] += 1
        if status != "holds" and first_issue is None:
            first_issue = n, status, deficit
    print(f"Integer block {start}..{last}, epsilon {epsilon}, {counts}")
    if first_issue:
        i, result, interval = first_issue
        print(f"First issue at {i} ({result}), normalized prime deficit {display(interval)}")
    print(f"At n = {last}, normalized prime deficit {display(deficit)}, "
          f"repeats {display(extra)}, squares {display(squares)}")
    return 1 if counts["violated"] else 2 if counts["unresolved"] else 0


def check():
    count = check_jumps()
    assert count == 3480
    assert log_bounds(1) == (0, 0)
    assert LOG_TWO[0] * 10**12 > 693147180559 * SCALE
    assert LOG_TWO[1] * 10**12 < 693147180560 * SCALE
    assert verdict((2, 2), 16, Fraction(1, 4)) == "holds"
    assert verdict((1, 3), 16, Fraction(1, 4)) == "unresolved"
    assert verdict((3, 4), 16, Fraction(1, 4)) == "violated"

    # For small samples construct every layer directly using gcd. Use
    # trial division here so a sieve or prime-power bug cannot self-confirm.
    lcm, radical = [1], [1]
    for x in range(1, 12**3 + 1):
        prime = x > 1 and all(x % d for d in range(2, isqrt(x) + 1))
        lcm.append(x * lcm[-1] // gcd(x, lcm[-1]))
        radical.append(radical[-1] * (x if prime else 1))

    def overlaps(value, interval, denom, offset=0, sign=1):
        a, b = log_bounds(value)
        lo, hi = sorted(offset + sign * Fraction(v, SCALE * denom) for v in (a, b))
        return max(lo, interval[0]) <= min(hi, interval[1])

    failed, checked = [], 0
    for n, deficit, extra, squares in enclosures(1, 64):
        checked += 1
        for lo, hi in (deficit, extra, squares):
            assert 0 <= hi - lo < Fraction(1, 10**12)
        if n <= 12:
            cuts = [n**3 // j for j in range(1, n+1)]
            P = prod(lcm[x] for x in cuts)
            Q = prod(radical[x] for x in cuts)
            S = prod(radical[isqrt(x)] for x in cuts)
            assert P % Q == 0 and (P // Q) % S == 0
            center = sum(Fraction(n, j) for j in range(1, n+1))
            assert overlaps(Q, deficit, n*n, center, -1)
            assert overlaps(P // Q, extra, n*n)
            assert overlaps(S, squares, n*n)
        if n >= 16:
            assert verdict(deficit, n, Fraction(1, 3)) == "holds"
            status = verdict(deficit, n, Fraction(1, 4))
            assert status != "unresolved"
            if status == "violated":
                failed.append(n)
    assert checked == 64 and failed == list(range(16, 24)) + [25]
    print(f"PASS layers: {count} adjacent splits, {checked} cube samples, "
          f"12 direct LCM products, {len(failed)} expected quarter-power violations")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--start", type=int)
    parser.add_argument("--epsilon", type=Fraction)
    args = parser.parse_args()
    if args.start is None and args.epsilon is None:
        check()
        return 0
    if not args.start or args.start < 1 or not args.epsilon or args.epsilon <= 0:
        parser.error("Supply both a positive integer --start and a positive rational --epsilon")
    return report(args.start, args.epsilon)


if __name__ == "__main__":
    raise SystemExit(main())
