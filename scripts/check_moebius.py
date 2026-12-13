"""Compare the Möbius recurrence with a direct Taylor expansion."""

from fractions import Fraction
from math import comb, factorial, fsum, isclose, log


def derivative(x, m):
    """Unnormalized recurrence for exp(-xz/(1-z)) at zero."""
    if m == 0:
        return 1
    a, b = 1, -x
    for k in range(m - 1):
        a, b = b, (2 * (k + 1) - x) * b - k * (k + 1) * a
    return b


def expansion(x, m):
    """Extract [z^m] by expanding the exponential and (1-z)^(-j)."""
    if m == 0:
        return 1
    return sum(comb(m - 1, j - 1) * (-x)**j / factorial(j)
               for j in range(1, m + 1))


def moebius_sieve(stop):
    mu = [1] * stop
    mu[0] = 0
    composite = bytearray(stop)
    for p in range(2, stop):
        if not composite[p]:
            for n in range(p, stop, p):
                composite[n] = 1
                mu[n] *= -1
            for n in range(p * p, stop, p * p):
                mu[n] = 0
    return mu


def main():
    if not __debug__:
        raise SystemExit("Run without -O to keep assertions enabled")
    checks = 0
    for j in range(-12, 13):
        x = Fraction(j, 3)
        for m in range(21):
            assert derivative(x, m) == factorial(m) * expansion(x, m), (x, m)
            checks += 1
    print(f"Exact recurrence checks: {checks}")

    mu = moebius_sieve(64**3)
    assert mu[:11] == [0, 1, -1, -1, 0, -1, 1, -1, 0, 0, 1]
    # Independent sieve invariant from the divisor sum of the Möbius function.
    sums = [0] * len(mu)
    for d, value in enumerate(mu):
        if value:
            for n in range(d, len(mu), d):
                sums[n] += value
    assert sums[1] == 1 and not any(sums[2:])

    for m in range(4):
        stop = 64**m
        rows = [mu[n] * derivative(3 * log(n), m) / n**2 for n in range(1, stop)]
        terms = [mu[n] * expansion(3 * log(n), m) / n**2 for n in range(1, stop)]
        a = fsum(rows) / factorial(m)
        b = fsum(map(abs, rows)) / factorial(m)
        assert isclose(a, fsum(terms), rel_tol=1e-13, abs_tol=1e-14), (m, a)
        assert isclose(b, fsum(map(abs, terms)), rel_tol=1e-13, abs_tol=1e-14), (m, b)
        assert abs(a) <= b
        print(f"m={m}, n < {stop}, A_m ≈ {a:.12g}, B_m ≈ {b:.12g}")
    print("PASS: Möbius recurrence, sieve and finite sums")


if __name__ == "__main__":
    main()
