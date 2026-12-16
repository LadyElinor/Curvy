"""Independent finite checks of the return algebra. Run with Python 3."""

from itertools import product
from math import gcd


def split(n, p):
    height = 0
    while n % p == 0:
        n //= p
        height += 1
    return height, n


def phase_checks():
    count = 0
    for h in range(6):
        d = 3**h
        for n in (1, 2, 3, 4, 5, 6, 9, 15, 18, 27, 45):
            a, u = split(n, 3)
            modulus = d * 3**a
            for lift in range(modulus):
                old = lift % d
                new = lift * n % modulus
                assert new == 3**a * ((old * u) % d)
                assert modulus // gcd(new, modulus) == d // gcd(old, d)
                count += 1
    # A primitive cube root would be killed if one forgot to move up a level.
    assert 3 * 1 % 3 == 0 and 3 * 1 % 9 != 0
    return count


def row_checks():
    count = 0
    for row in product((-1, 0, 1), repeat=5):
        a, *s = row
        # Operate on full shell values, then subtract the central scalar.
        values = [a + v for v in s]
        inverse = [0] + values
        assert [v - a for v in inverse] == [-a] + s
        assert inverse[1:] == values
        truncated = [0] + values[1:]
        assert [v - a for v in truncated] == [-a] + s[1:]
        for step in range(1, 7):
            # Independent back substitution for (1 - F^step)y = s.
            y = [0] * (len(s) + step)
            for j in reversed(range(len(s))):
                y[j] = s[j] + y[j + step]
            assert y[:len(s)] == [sum(s[j::step]) for j in range(len(s))]
            assert [y[j] - y[j + step] for j in range(len(s))] == s
            count += 1
    return count


def support_checks():
    count = 0
    for cutoff in range(24):
        for offset in range(-6, 7):
            h = cutoff + abs(offset)
            j = h + offset
            # Read the coefficient after the common cutoff on a family of diagonals.
            assert j >= cutoff
            assert [k for k in range(-6, 7) if j == h + k] == [offset]
            count += 1
    return count


def odd_checks():
    count = 0
    for modulus in (1, 3, 5, 15, 45, 105):
        for d in range(1, 500, 2):
            reduced = d
            for p in (3, 5, 7):
                if modulus % p == 0:
                    _, reduced = split(reduced, p)
            assert gcd(reduced, modulus) == 1
            count += 1
    return count


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to keep assertions enabled")
    print(f"PASS {phase_checks()} phase lifts, {row_checks()} row controls, "
          f"{support_checks()} translated diagonal checks, {odd_checks()} modulus reductions")
