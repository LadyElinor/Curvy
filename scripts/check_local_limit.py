"""Exact polynomial analogues of the local inverse system over Q.
The common indeterminate tests the algebra only. It is not a common p^(-s).
"""
from fractions import Fraction as Q
from itertools import product
import sys

if not __debug__:
    sys.exit("Run without -O to keep assertions enabled")


def trim(a):
    a = list(map(Q, a))
    while a and not a[-1]:
        a.pop()
    return tuple(a)


def mul(a, b):
    out = [0]*(len(a)+len(b))
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] += x*y
    return trim(out)


def divide(a, b):
    a, b = list(trim(a)), trim(b)
    assert b
    q = [0]*max(0, len(a)-len(b)+1)
    while len(a) >= len(b):
        k = len(a)-len(b)
        q[k] = a[-1]/b[-1]
        for j, x in enumerate(b):
            a[k+j] -= x*q[k]
        while a and not a[-1]:
            a.pop()
    return trim(q), tuple(a)


def mod(a, b):
    return divide(a, b)[1]


def gcd_degree(a, b):
    while b:
        a, b = b, mod(a, b)
    return len(a)-1


def value(a, z):
    return sum(x*z**j for j, x in enumerate(a))


def inverse(d, z):
    # Divide d(X)-d(z) by X-z. Normalize to invert X-z modulo d.
    c = value(d, z)
    assert c
    q, r = divide(d, (-z, 1))
    assert r == (c,)
    inv = trim(-x/c for x in q)
    assert mod(mul((-z, 1), inv), d) == mod((1,), d)
    return inv


def local(p):
    roots = sum((x**3-4*x+1) % p == 0 for x in range(p))
    split = sum((r*r-r-57) % p == 0 for r in range(p))
    # Finite sample only. The independent residue bridge checks a wider range.
    represented = any(abs(a*a+a*b-57*b*b) == p
                      for b in range(-6, 7) for a in range(-80, 81))
    cubic = {0: (1, 1, 1), 1: (1, 0, -1), 2: (1, -1), 3: (1, -2, 1)}[roots]
    quadratic = ((1, 0, -1) if split == 0 else (1, -1) if split == 1 else
                 (1, -2, 1) if represented else (1, 1, 1))
    assert cubic == quadratic
    return cubic


def check():
    ps = (2, 3, 7, 37, 229)
    factors = {p: local(p) for p in ps}
    stages = {}
    for mask in product((False, True), repeat=len(ps)):
        s = frozenset(p for p, take in zip(ps, mask) if take)
        d = (1,)
        for p in sorted(s):
            d = mul(d, factors[p])
        stages[s] = d
    assert value(stages[frozenset({229})], Q(1)) == 0
    full = stages[frozenset(ps)]
    # Coincident factors produce higher jets. Pairwise CRT would lose these.
    assert gcd_degree(full, (1, -3, 3, -1)) == 3
    assert gcd_degree(full, (1, -5, 10, -10, 5, -1)) == 5
    chains = 0
    v = tuple(range(1, 15))
    for s, a in stages.items():
        for t, b in stages.items():
            if s <= t:
                assert not mod(b, a)
                assert mod(mul((0, 1), mod(v, b)), a) == mod(mul((0, 1), mod(v, a)), a)
                for u, c in stages.items():
                    if t <= u:
                        chains += 1
                        assert mod(mod(mod(v, c), b), a) == mod(v, a)
    assert chains == 4**len(ps)
    for z in (Q(0), Q(1, 2), Q(-2, 3)):
        inverses = {s: inverse(a, z) for s, a in stages.items()}
        for s, a in stages.items():
            for t in stages:
                if s <= t:
                    assert mod(inverses[t], a) == inverses[s]
        assert mod(mul((-z, 1), inverses[frozenset(ps)][:2]), full) != (1,)
    # A coarse representative cannot simply be copied into a finer quotient.
    assert not mod(factors[2], factors[2])
    assert mod(factors[2], stages[frozenset({2, 7})])
    # Count the curve and derive its global numerator directly.
    n = 1+sum((y*y-x**3-x-1) % 5 == 0 for x, y in product(range(5), repeat=2))
    numerator = (1, n-6, 5)
    assert n == 9 and numerator == (1, 3, 5)
    assert gcd_degree(numerator, full) == 0
    for degree in range(1, 65):
        orbit = (1,)+(0,)*(degree-1)+(-1,)
        assert gcd_degree(numerator, orbit) == 0
    # Inserting the desired relation into a source forces agreement by design.
    assert gcd_degree(numerator, mul(full, numerator)) == 2
    assert gcd_degree(numerator, (1, -3, 5)) == 0
    print(f"PASS local limit: {len(stages)} stages, {chains} chains, "
          "729 inverse restrictions, 64 orbit degrees, repeated factors and mutants")


if __name__ == "__main__":
    check()
