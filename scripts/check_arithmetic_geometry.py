"""Exact small controls for the four arithmetic and spectral calculations."""

from fractions import Fraction
from itertools import product
from math import gcd


def split5(x):
    """Write a nonzero fraction as 5^v times a unit and reduce the unit."""
    assert x
    v, a, b = 0, x.numerator, x.denominator
    while a % 5 == 0:
        a //= 5
        v += 1
    while b % 5 == 0:
        b //= 5
        v -= 1
    return v, (a * pow(b, -1, 5)) % 5


def tame(x, y):
    v, a = split5(x)
    w, b = split5(y)
    return pow(-1, v*w, 5) * pow(b, v, 5) * pow(a, -w, 5) % 5


def check_symbols():
    values = {Fraction(i, j) for i in range(-30, 31) if i for j in range(1, 16)}
    for x in values - {1}:
        assert tame(x, 1-x) == 1
    for x, y in product(values, (Fraction(-1, 5), Fraction(5, 3), 2, 25)):
        for z in (3, 5, Fraction(-5, 2)):
            assert tame(x*y, z) == tame(x, z)*tame(y, z) % 5
            assert tame(z, x*y) == tame(z, x)*tame(z, y) % 5
    assert tame(3, 5) == tame(3, 2)*tame(5, 2) % 5 == 2
    for n in range(7):
        size = 2**n
        powers = {pow(u, size, 5) for u in range(1, 5)}
        order = next(i for i in range(1, 5) if pow(2, i, 5) in powers)
        assert order == gcd(size, 4)
        valid = True
        for a, b in product(range(2*size), repeat=2):
            diff = a*b - (a % size)*(b % size)
            valid &= diff % 4 == 0
            assert pow(2, diff, 5) in powers
        assert valid == (n >= 2)
        for m in (1, 2, 3):
            image = {((a << m) % (size << m), (b << m) % (size << m))
                     for a, b in product(range(size), repeat=2)}
            assert len(image) == size*size
            assert all((a*b) % 4 == 0 for a, b in image)
    print(f"Steinberg checks on {len(values)-1} fractions and 7 dyadic levels")


def roots(a, p):
    return {x for x in range(p) if x*x % p == a % p}


def check_triples():
    for q, sign in ((61, -1), (241, 1)):
        primes = (5, 41, q)
        assert all(roots(a, p) for a, p in product(primes, repeat=2) if a != p)
        alpha = {(-11+4*r) % q for r in roots(5, q)}
        assert len(alpha) == 2
        a, b = alpha
        assert a*b % q == 41
        for c in alpha:
            assert bool(roots(c, q)) == (sign == 1)
            assert pow(c, (q-1)//2, q) == sign % q
        # Count solutions of all three equations independently of the sign formula.
        count = sum(len(roots(-11+4*r, q)) for r, _ in product(roots(5, q), roots(41, q)))
        assert count == (0 if q == 61 else 8)
        print(f"Third prime {q}, alpha values {sorted(alpha)}, {count} root triples")


def check_transverse():
    count = 0
    for p, r, n, m in product((2, 3), range(3), range(3), range(3)):
        # The return moves from depth n to n+m. Energies use normalized counting.
        step = p**m
        source = list(product(range(p**n), repeat=r))
        target = list(product(range(p**(n+m)), repeat=r))
        image = {tuple(step*k for k in x): (j % 7)-3 for j, x in enumerate(source)}
        assert len(image) == len(source)
        assert len(image)*step**r == len(target)
        E = Fraction(sum(((j % 7)-3)**2 for j in range(len(source))), len(source))
        pushed = Fraction(sum(image.get(y, 0)**2 for y in target), len(target))
        assert step**r*pushed == E
        assert (step*pushed == E) == (m == 0 or r == 1)
        # Cancel the square root from both sides of the adjoint identity.
        g = {y: sum(y)+1 for y in target}
        lhs = sum(image.get(y, 0)*g[y] for y in target)
        rhs = sum(((j % 7)-3)*g[tuple(step*k for k in x)] for j, x in enumerate(source))
        assert Fraction(lhs*step**r, len(target)) == Fraction(rhs, len(source))
        count += 1
    print(f"Transverse mass, energy and adjoint checks on {count} grids")


def check_spectra():
    # Synthetic data. A reciprocal pair can cancel against a pair of opposite sign.
    # There is no use of tabulated zeta zeros or a numerical inference about RH.
    for a in (Fraction(1), Fraction(5, 4), Fraction(2)):
        bases = (a, 1/a, -a, -1/a)
        for k in (1, 2, 5):
            mass = k*len(bases)
            energy = k*sum(x*x for x in bases)
            assert 2*(energy-mass) == k*sum((abs(x)-1/abs(x))**2 for x in bases)
            assert (energy == mass) == (a == 1)
            for m in range(1, 9):
                w = k*sum(x**m for x in bases)
                assert (abs(w) <= mass) == (m % 2 == 1 or a == 1)
                u, v = w, -abs(w)
                form = mass*(u*u+v*v) + 2*w*u*v
                assert form == 2*w*w*(mass-abs(w))
                assert (form < 0) == (abs(w) > mass)
    print("Synthetic reciprocal spectra, including cancellation at all odd times")


def main():
    if not __debug__:
        raise SystemExit("Run without -O to keep assertions enabled")
    check_symbols()
    check_triples()
    check_transverse()
    check_spectra()
    print("PASS: arithmetic relations, transverse scaling and trace positivity controls")


if __name__ == "__main__":
    main()
