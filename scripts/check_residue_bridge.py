"""Independent finite controls via the cubic quotient algebra over F_p."""
from collections import Counter
from math import isqrt
import sys

if not __debug__:
    sys.exit("Run without -O to keep assertions enabled")


def mul(a, b, p):
    c = [0]*5
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            c[i+j] += u*v
    # x^3 = 4x - 1
    for k in (4, 3):
        c[k-2] += 4*c[k]
        c[k-3] -= c[k]
    return tuple(t % p for t in c[:3])


def power(a, n, p):
    b = (1, 0, 0)
    while n:
        if n % 2:
            b = mul(a, b, p)
        a = mul(a, a, p)
        n //= 2
    return b


def norm(a, b):
    return a*a + a*b - 57*b*b


def norm_witness(p):
    # Balance the two embeddings by a power of 7+omega, as in the proof guide.
    for b in range(isqrt(19*p//229)+1):
        for sign in (1, -1):
            d = 229*b*b + sign*4*p
            if d < 0:
                continue
            t = isqrt(d)
            if t*t == d and (t-b) % 2 == 0:
                a = (t-b)//2
                assert norm(a, b) == sign*p
                return a, b
    return None


def classify(p):
    x = (0, 1, 0)
    y = power(x, p, p)
    yy = mul(y, y, p)
    # Frobenius columns 1, x^p, x^(2p) in the quotient.
    det = (y[1]*yy[2]-y[2]*yy[1]) % p
    if p == 229:
        assert det == 0
        assert norm_witness(p) is not None
        return "ramified"
    assert det != 0
    # Multiplication by x^p-x is singular iff gcd(f,x^p-x) has positive degree.
    a, b, c = y[0], y[1]-1, y[2]
    u, v, w = mul((a, b, c), x, p)
    r, s, t = mul((u, v, w), x, p)
    has_root = (a*(v*t-w*s)-u*(b*t-c*s)+r*(b*w-c*v)) % p == 0
    if p <= 500:
        assert has_root == any((i**3-4*i+1) % p == 0 for i in range(p))
    if p == 2:
        assert has_root and y != x
        assert all((i*i-i-57) % p for i in range(p))
        assert norm_witness(p) is None
        return "inert"
    legendre = pow(229, (p-1)//2, p)
    assert det == legendre
    witness = norm_witness(p)
    if legendre == p-1:
        assert has_root and y != x and witness is None
        return "inert"
    assert legendre == 1 and has_root == (y == x)
    assert has_root == (witness is not None)
    if witness is None:
        return "nonprincipal"
    a, b = witness
    assert b % p
    root = -a*pow(b, -1, p) % p
    other = (1-root) % p
    assert root != other
    for z in (root, other):
        assert (z*z-z-57) % p == 0
        assert ((a+b*z) % p == 0) != ((-a-b+b*z) % p == 0)
    return "principal"


counts = Counter()
for p in range(2, 50001):
    if all(p % d for d in range(2, isqrt(p)+1)):
        counts[classify(p)] += 1
assert sum(counts.values()) == 5133
assert classify(2) == classify(7) == "inert"
assert classify(3) == classify(5) == "nonprincipal"
assert classify(37) == "principal" and classify(229) == "ramified"
# Negative controls. A square discriminant need not give a principal ideal,
# and an isolated cubic root at an inert prime cannot imply norm representation.
assert pow(229, 1, 3) == 1 and norm_witness(3) is None
assert any((i**3-4*i+1) % 7 == 0 for i in range(7)) and norm_witness(7) is None
assert pow(229, 114, 229) == 0
print("PASS residue bridge:", dict(counts), "through 50000, independent root and norm tests")
