"""Compare Frobenius fixed-root counts with the cubic Euler recurrences."""

from math import isqrt

if not __debug__:
    raise SystemExit("Run without -O to keep assertions enabled")

# Polynomials in ascending degree, reduced over F_p.
F = [1, -4, 0, 1]


def trim(a, p):
    a = [x % p for x in a]
    while a and not a[-1]:
        a.pop()
    return a


def remainder(a, b, p):
    a = trim(a, p)
    while len(a) >= len(b):
        t = a[-1] * pow(b[-1], -1, p)
        for i, x in enumerate(reversed(b), 1):
            a[-i] -= t * x
        a = trim(a, p)
    return a


def times(a, b, p):
    c = [0] * 5
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i + j] += x * y
    return remainder(c, F, p)


def step(a, p):
    result, n = [1], p
    while n:
        if n % 2:
            result = times(result, a, p)
        a = times(a, a, p)
        n //= 2
    return result


def fixed(a, p):
    """deg gcd(f, X^(p^m) - X) counts distinct roots even at 229."""
    b = a + [0, 0]
    b[1] -= 1
    u, v = F, trim(b, p)
    while v:
        u, v = v, remainder(u, v, p)
    return len(u) - 1


def check_cubic():
    assert -4 * (-4)**3 - 27 == 229
    seen = {}
    for p in range(2, 1001):
        if any(p % d == 0 for d in range(2, isqrt(p) + 1)):
            continue
        roots = [x for x in range(p) if (x**3 - 4*x + 1) % p == 0]
        if p == 229:
            assert roots == [29, 171]
            assert [x for x in roots if (3*x*x - 4) % p == 0] == [29]
            # One fixed line. Omitting this prime would give all zeros.
            expected = [1] * 12
        else:
            # Euler polynomial 1 - t X + d X^2 on the standard representation.
            t, d = {0: (-1, 1), 1: (0, -1), 3: (2, 1)}[len(roots)]
            seq = [2, t]
            for _ in range(11):
                seq.append(t * seq[-1] - d * seq[-2])
            expected = seq[1:]
        a, values = [0, 1], []
        for _ in range(12):
            a = step(a, p)
            values.append(fixed(a, p) - 1)
        assert values == expected, (p, values, expected)
        seen[p] = values
    assert len(seen) == 168
    assert seen[2] == [0, 2] * 6
    assert seen[3] == [-1, -1, 2] * 4
    assert seen[229] == [1] * 12
    assert set(v[0] for v in seen.values()) == {-1, 0, 1, 2}


def check_orientation():
    # Exponents of i for both choices of a primitive odd character modulo 5.
    for sign in (1, -1):
        chi = {pow(2, j, 5): sign*j % 4 for j in range(4)}
        assert chi[4] == 2 and (2 * chi[2]) % 4 == 2
        for a in chi:
            assert chi[pow(a, -1, 5)] == -chi[a] % 4
            for b in chi:
                assert chi[a*b % 5] == (chi[a] + chi[b]) % 4
        assert chi[3] == (chi[2] + 2) % 4


if __name__ == "__main__":
    check_cubic()
    check_orientation()
    print("PASS 168 primes, 2016 Frobenius powers and both quartic orientations")
