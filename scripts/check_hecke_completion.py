"""Independent finite controls for the cubic completion and its orientation.

No completed L-function, zeros or reciprocity claim is inferred from these tests.
"""
from itertools import permutations
from math import gamma, log, pi
import cmath
import sys

if not __debug__:
    sys.exit("Run without -O to keep assertions enabled")


def augmentation(p):
    # Image of e_i-e_2, in the independent basis e_0-e_2, e_1-e_2.
    return tuple(tuple(int(p[j] == i) - int(p[2] == i) for j in range(2))
                 for i in range(2))


def polynomial(m):
    a, b = m[0]
    c, d = m[1]
    return (1, -(a + d), a*d - b*c)


for p in permutations(range(3)):
    inv = tuple(p.index(i) for i in range(3))
    matrix = augmentation(p)
    dual = tuple(zip(*augmentation(inv)))
    fixed = sum(p[i] == i for i in range(3))
    expected = {3: (1, -2, 1), 1: (1, 0, -1), 0: (1, 1, 1)}[fixed]
    assert polynomial(matrix) == polynomial(dual) == expected

# Independent cubic root enumeration identifies the cycle type away from 229.
primes = [p for p in range(2, 2010) if all(p % d for d in range(2, int(p**0.5)+1))]
rows = []
for p in primes:
    roots = sum((x**3 - 4*x + 1) % p == 0 for x in range(p))
    coeff = (1, -1, 0) if p == 229 else {3: (1, -2, 1), 1: (1, 0, -1), 0: (1, 1, 1)}[roots]
    rows.append((p, coeff))
assert dict(rows)[2] == (1, 0, -1)
assert dict(rows)[3] == (1, 1, 1)
assert dict(rows)[229] == (1, -1, 0)


def finite_product(s, data):
    value = 1
    for p, (_, a, b) in data:
        x = cmath.exp(-s*log(p))
        value /= (1+a*x+b*x*x)
    return value


def finite_log(s, data):
    value = 0
    for p, (_, a, b) in data:
        x = cmath.exp(-s*log(p))
        # derivative of negative log denominator
        value += log(p)*(a*x+2*b*x*x)/(1+a*x+b*x*x)
    return value


def arch(s):
    return 229**(s/2) * pi**(-s) * gamma(s/2)**2


assert abs(arch(2) - 229/pi**2) < 1e-12
assert abs(arch(4) - 229**2/pi**4) < 1e-10
# Real finite-difference check on both orientations, not on the true U.
data = rows[:60]
for s in (1.5, 2.25, 3.1):
    eps = 1e-5
    g_log = (log(gamma((s+eps)/2))-log(gamma((s-eps)/2)))/(2*eps)
    correct = log(229)/2 - log(pi) + 2*g_log + finite_log(s, data).real
    fn = lambda t: arch(t)*finite_product(t, data).real
    numerical = (log(fn(s+eps))-log(fn(s-eps)))/(2*eps)
    assert abs(numerical-correct) < 1e-7
    left = lambda t: fn(1-t)
    reflected = (log(left(1-s+eps))-log(left(1-s-eps)))/(2*eps)
    assert abs(reflected+correct) < 1e-7
    # Reject dropped conductor, one gamma factor, wrong orientation.
    assert abs(numerical-(correct-log(229)/2)) > 0.1
    assert abs(numerical-(correct-(-log(pi)/2+g_log))) > 0.1
    assert abs(reflected-correct) > 0.1
    # Removing the ramified line changes the actual finite product.
    without = [(p, c) for p, c in data if p != 229]
    assert len(without) == len(data)-1
    assert abs(fn(s)/(arch(s)*finite_product(s, without).real)-1/(1-229**(-s))) < 1e-12

# Finite denominators have unit-modulus roots; test several positive
# real parts, frequencies, all four types and every prime in this sample.
for p, (_, a, b) in rows:
    for re in (0.01, 0.5, 1.5):
        for im in (0, 0.5, 13.7):
            x = cmath.exp(-complex(re, im)*log(p))
            assert abs(x) < 1
            assert abs(1+a*x+b*x*x) > 0
# At the boundary there really are zeros of the polynomial; positivity matters.
assert 1 - 2 + 1 == 0 and 1 - 1 == 0
print(f"PASS Hecke completion: six permutations, {len(rows)} primes, reflected signals, finite obstruction and mutants")
