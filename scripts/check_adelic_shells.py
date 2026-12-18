"""Exact nonunit-shell controls; log p is kept as a formal primitive length."""
from fractions import Fraction as Q
from itertools import product
from math import prod
import sys

if not __debug__:
    raise SystemExit("Run without -O to keep assertions enabled")

PRIMES = (2, 3, 5, 7, 11)
DEPTHS = (1, 2, 3)
POWERS = (1, 2, 3, 4)
BOUND = 120


def valuation(n, p):
    assert n != 0
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k


def norm(q, p):
    return Q(p) ** (valuation(q.denominator, p) - valuation(q.numerator, p))


def factor(n):
    """Independent integer trial division; no prime-shell input."""
    out = {}
    p = 2
    while p * p <= n:
        while n % p == 0:
            out[p] = out.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        out[n] = 1
    return out


def shell_average(p, k, d, orientation):
    """Normalize unit cosets to total mass one, i.e. factor out log p."""
    units = [v for v in range(1, p**d) if v % p]
    assert len(units) == (p - 1) * p**(d - 1)
    raw = Q(0)
    signed_squares = set()
    # t = log |u^-1|. k>0 gives positive t for u=p^k v.
    for v in units:
        u = Q(p) ** (orientation * k) * v
        a = norm(u, p)
        b = norm(1 - u, p)
        assert b > 0
        raw += Q(1, len(units)) / b
        # Negative centered mass divided by log p is -sqrt(a)/b.
        # Its sign and rational square determine it exactly.
        signed_squares.add((-1, a / b**2))
    assert len(signed_squares) == 1
    return raw, signed_squares.pop(), len(units)


def controls():
    samples = cases = 0
    for p, k, d, orientation in product(PRIMES, POWERS, DEPTHS, (1, -1)):
        raw, centered, count = shell_average(p, k, d, orientation)
        assert raw == (1 if orientation == 1 else Q(1, p**k))
        assert centered == (-1, Q(1, p**k))
        cases += 1
        samples += count

    # Add place contributions, indexed exactly by time ±log n. Support
    # excludes the unit shell, and prime-power factorization gives a single p.
    # Store (primitive length label p, sign, squared normalized coefficient).
    # Do not add squares: assert uniqueness before assigning each atom.
    atoms = {}
    for p in PRIMES:
        n = p
        k = 1
        while n <= BOUND:
            for orientation in (1, -1):
                raw, square, _ = shell_average(p, k, 2, orientation)
                key = (orientation, n)
                assert key not in atoms
                atoms[key] = (p, *square)
                assert raw == (1 if orientation == 1 else Q(1, n))
            n *= p
            k += 1
    for n in range(1, BOUND + 1):
        f = factor(n)
        expected = None
        if len(f) == 1:
            p = next(iter(f))
            if p in PRIMES:
                expected = (p, -1, Q(1, n))
        for orientation in (1, -1):
            assert atoms.get((orientation, n)) == expected
    for n, p in ((2, 2), (3, 3), (4, 2), (8, 2), (9, 3)):
        assert atoms[(1, n)] == atoms[(-1, n)] == (p, -1, Q(1, n))
    assert all((s, n) not in atoms for s in (-1, 1) for n in (1, 6, 10, 12, 15))
    # No signed-time atom in 0<|t|<log 2; unit-shell regularization is excluded.
    assert min(n for _, n in atoms) == 2

    # Contrast local additive support with a product image fraction:
    # independent coordinate images in Z/p^(k+d)Z and Z/q^(j+d)Z.
    # Enumerate small images rather than assuming the product formula.
    mixed = 0
    for p, q in ((2, 3), (2, 5), (3, 5)):
        for k, j in product((1, 2), repeat=2):
            n = p**k * q**j
            if n > BOUND:
                continue
            a, b = p**(k+1), q**(j+1)
            image_a = {p**k * x % a for x in range(a)}
            image_b = {q**j * y % b for y in range(b)}
            fraction = Q(len(image_a) * len(image_b), a*b)
            assert fraction == Q(1, n) > 0
            assert (1, n) not in atoms and (-1, n) not in atoms
            # A hypothetical Cartesian convolution introduces such a mixed
            # time; an image fraction itself is NOT a distributional trace.
            mixed += 1

    # Adding an independent same-prime digit direction attenuates inverse
    # return mass, whereas the desired one-place shell factor is unchanged.
    tower = 0
    for p, k, r in product((2, 3, 5), (1, 2), (1, 2, 3)):
        modulus = p**(k+1)
        image_size = len({p**k*x % modulus for x in range(modulus)})
        inverse = Q(image_size, modulus)**r
        # square of centered coefficient relative to log p
        actual = inverse**2 * p**k
        target = Q(1, p**k)
        assert (actual == target) == (r == 1)
        if r > 1:
            assert 0 < actual < target
        tower += 1

    print(f"PASS adelic_shells: {cases} shell cases, {samples} unit representatives, "
          f"{len(atoms)} signed atoms, {2*BOUND} support checks, "
          f"{mixed} mixed-product exclusions, {tower} tower comparisons")


if __name__ == "__main__":
    controls()
