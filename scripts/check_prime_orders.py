"""Finite checks for the order-three comparison. Use --bounded for the C++ search."""

import argparse
from fractions import Fraction as F
from math import gcd, prod
from pathlib import Path
import subprocess
import tempfile

if not __debug__:
    raise SystemExit("Run without -O to keep assertions enabled")


def orders(n):
    assert n > 0
    result = {}
    p = 2
    while p*p <= n:
        while n % p == 0:
            result[p] = result.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        result[n] = 1
    return result


def selected(n):
    return prod(p for p, e in orders(n).items() if p >= 5 and e == 3)


def cells():
    count = 0
    for u in range(1, 4097):
        factors = orders(u)
        # Depth four from the index of the congruence, without order data.
        assert selected(u) == prod(p for p in factors if p >= 5
                                   and gcd(p**4, (p-1)*u) == p**3)
        radical = prod(factors)
        assert u % (selected(u)**3) == 0
        assert (u // radical) % (selected(u)**2) == 0
    assert selected(2**3 * 3**3 * 5**3 * 7**4) == 5
    assert selected(5) == selected(25) == 1 and selected(5 * 25) == 5
    for p in (2, 3, 5, 7):
        for k in (1, 2, 3, 4):
            m = p**k
            for u in (1, p, p**2, p**3, p**4, p+1):
                # First output a fixes x. Enumerate every surviving column.
                step = gcd(m, u)
                for a in {0, 1, m-1}:
                    got = {(a-u*y + p*u*y) % m for y in range(m)}
                    assert got == set(range(a % step, m, step))
                    count += 1
    return count


def flags_and_fibres():
    # The field need not split all fibres. Compare direct equations with
    # the two root extractions, even when both sets of points are empty.
    count = 0
    for p in (13, 37, 61, 73, 97):
        field = range(p)
        i = next(x for x in field if x*x % p == p-1)
        z = next(x for x in field if (x*x+x+1) % p == 0)
        flags = set()
        for u in field:
            if pow(u, 6, p) == 1:
                a, b = (1-u) % p, (z-z*z*u) % p
                assert a or b
                flags.add(b*pow(a, -1, p) % p if a else None)
            left = ((u**3-i)**4 - (u**3+i)**4) % p
            assert left == -8*i*u**3*(u**6-1) % p
        assert flags == {None, 0, 1, p-1, p-2, (p-1)//2}
        for base in range(2, p):
            for m, alpha in ((2, 1), (4, i)):
                # Expand the two equations independently of the lift's
                # choice of alpha so a bad twist cannot pass both checks.
                if m == 2:
                    direct = {u for u in field if
                              ((1-base)*(u**6+1) - 2*(1+base)*u**3) % p == 0}
                else:
                    direct = {u for u in field if
                              ((1-base)*(u**12-6*u**6+1)
                               + 4*i*(1+base)*(u**3-u**9)) % p == 0}
                lifted = set()
                for r in field:
                    if pow(r, m, p) == base:
                        assert r not in (0, 1, p-1)
                        target = alpha*(1+r)*pow(1-r, -1, p) % p
                        points = {u for u in field if pow(u, 3, p) == target}
                        assert lifted.isdisjoint(points)
                        lifted.update(points)
                assert direct == lifted
                count += 1
    return count


def pivots():
    count = 0
    for q in (2, 3, 4, 5, 9):
        for i in range(9):
            x = F(i, 4)
            for j in range(i, 10):
                c = F(j, 4)
                for k in range(-8, 13):
                    d = F(k, 4)
                    low = min(x, d)
                    v = min(1, q*max(x-d, 0))
                    w = min(1, q*max(d-x, 0))
                    high = min(c+v, q*x+1+w)/q - x/2
                    joint = min(x/2+c/q, x/2+d+F(1, q),
                                3*x/2+F(2, q), d-x/2+(c+1)/q)
                    assert low+high == joint
                    count += 1
    for p in (2, 3, 5, 7):
        for m in range(3, 32):
            raw = F("0.10729")*m
            if p >= 5:
                raw = (3*F("0.10009") if m == 3 else
                       4*F("0.10729")+(m-4)*(F("0.30977")+F("0.15530"))/4)
            assert raw == (F("0.10729")*m - 3*F("0.00720")*(p >= 5 and m == 3)
                           + F("0.0089775")*max(0, m-4)*(p >= 5))
    return count


def full_numbers(limit):
    # Each integer e >= 3 is a sum of 3, 4 and 5. Allow repeats and
    # remove duplicates after generating all x^3 y^4 z^5.
    values = {1}
    for e in (3, 4, 5):
        previous = values
        values = set()
        for m in previous:
            b = 1
            while m*b**e <= limit:
                values.add(m*b**e)
                b += 1
    return values


def high_order_example():
    # Take 5Q on Y² = X³ - 34992 using the seed Q in §7. All coordinates
    # and the common denominator are computed with rational arithmetic.
    x, y = F(73), F(595)
    for j in range(1, 5):
        slope = 3*x*x/(2*y) if j == 1 else (y-595)/(x-73)
        new_x = slope*slope - x - 73
        x, y = new_x, slope*(x-new_x)-y
        assert y*y == x**3 - 34992
    f, g = (y+324)/(6*x), (y-324)/(6*x)
    h = f.denominator*g.denominator // gcd(f.denominator, g.denominator)
    assert f > 0 > g and (f*h).denominator == (g*h).denominator == 1
    a, b, c = int(-g*h)**3, int(f*h)**3, 9*h**3
    assert 0 < a <= b and a+b == c and gcd(a, b) == 1
    # This is 3-full by construction. No factorization of the other
    # large primes is needed to detect a strictly positive tail.
    assert c % 29**6 == 0 and c % 29**7 != 0
    assert gcd(c, 29**4) == 29**4 and gcd(c, 29**7) == 29**6


def triples():
    values = full_numbers(10**9)
    assert len(values) == 3721
    assert all(all(e >= 3 for e in orders(n).values()) for n in values)
    assert {n for n in values if n <= 5000} == {
        n for n in range(1, 5001) if all(e >= 3 for e in orders(n).values())}
    seq = sorted(values)
    hits = []
    for i, a in enumerate(seq):
        for b in seq[i:]:
            if a+b > 10**9:
                break
            if a+b in values and gcd(a, b) == 1:
                hits.append((a, b, a+b))
    assert hits == [(271**3, 9 * 438**3, 919**3)]
    a, b, c = hits[0]
    assert (selected(a), selected(b), selected(c)) == (271, 73, 919)
    p = selected(a)*selected(b)*selected(c)
    assert a*b*c <= p**8 and c <= p**4
    # A false generalization to all primitive sums. The direct search
    # for witnesses below is independent of the proof of the sieve.
    for k in range(4, 13):
        q = 5**k
        for t in range(1, q*q+1):
            c = q*t
            b = c-1
            if all(e < 3 for e in orders(b).values()) and all(
                    e < 3 for p, e in orders(c).items() if p != 5):
                break
        else:
            raise AssertionError("No sieve witness")
        assert selected(b)*selected(c) == 1
        assert orders(c)[5] >= k and q <= c <= q**3
    high_order_example()
    return len(hits)


def bounded_search():
    source = Path(__file__).with_name("prime_order_search.cpp")
    with tempfile.TemporaryDirectory() as tmp:
        binary = Path(tmp) / "search"
        subprocess.run(["c++", "-std=c++17", "-O3", str(source), "-o", str(binary)],
                       check=True)
        data = subprocess.check_output([str(binary)], text=True)
    counts = tuple(map(int, data.split()))
    assert counts == (23299, 546773, 271433350, 167, 258, 0), counts
    print("PASS bounded powers:", *counts)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bounded", action="store_true",
                        help="also search both signs below 2^57, needs a C++17 compiler")
    args = parser.parse_args()
    checks = cells(), flags_and_fibres(), pivots(), triples()
    if args.bounded:
        bounded_search()
    print("PASS prime orders: %d shared rows, %d fibres, %d pivot tests, "
          "%d primitive 3-full triple through 10^9" % checks)
