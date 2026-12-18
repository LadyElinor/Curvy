"""Independent exact point counts and closed-orbit/zeta tests over F_5."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
import sys

if not __debug__:
    raise SystemExit("Run without -O to keep assertions enabled")

P = 5
NMAX = 5


def trim(a):
    a = list(a)
    while a and a[-1] == 0:
        a.pop()
    return a


def remainder(a, b):
    """Polynomial remainder modulo a monic polynomial, over F_5."""
    a = trim(a)
    assert b and b[-1] == 1
    while len(a) >= len(b):
        c, shift = a[-1], len(a) - len(b)
        for i, x in enumerate(b):
            a[i + shift] = (a[i + shift] - c*x) % P
        a = trim(a)
    return a


def irreducible(f):
    """A reducible monic polynomial has a monic divisor of degree <= d/2."""
    d = len(f) - 1
    return all(remainder(f, g + (1,)) != []
               for k in range(1, d//2 + 1)
               for g in product(range(P), repeat=k))


def choose_modulus(d):
    for a in product(range(P), repeat=d):
        f = a + (1,)
        if irreducible(f):
            return f
    raise AssertionError("no irreducible modulus")


class Field:
    def __init__(self, d):
        self.d = d
        self.f = choose_modulus(d)
        assert irreducible(self.f) and len(self.f) == d+1
        self.elements = tuple(product(range(P), repeat=d))
        self.one = (1,) + (0,)*(d-1)
        self.zero = (0,)*d

    def add(self, x, y):
        return tuple((a+b) % P for a, b in zip(x, y))

    def mul(self, x, y):
        z = [0]*(2*self.d-1)
        for i,a in enumerate(x):
            for j,b in enumerate(y):
                z[i+j] = (z[i+j] + a*b) % P
        z = remainder(z, self.f)
        return tuple(z + [0]*(self.d-len(z)))

    def rhs(self, x):
        return self.add(self.add(self.mul(self.mul(x, x), x), x), self.one)


def count_points(d):
    F = Field(d)
    squares = Counter(F.mul(y,y) for y in F.elements)
    # Independent direct pair enumeration for three small extensions.
    rhs = [F.rhs(x) for x in F.elements]
    count = 1 + sum(squares[r] for r in rhs)  # unique point at infinity
    if d <= 3:
        square_list = [F.mul(y,y) for y in F.elements]
        direct = 1 + sum(r == s for r in rhs for s in square_list)
        assert count == direct
    # Every nonzero square fibre has two points (odd characteristic).
    assert squares[F.zero] == 1
    assert all(v == 2 for w,v in squares.items() if w != F.zero)
    assert len(F.elements) == P**d
    return count, F.f


def poly_eval(a, x):
    return sum(c*x**i for i,c in enumerate(a))


def controls():
    # E: y²=x³+x+1. Discriminant -16(4+27) is nonzero mod 5.
    assert (-16*(4+27)) % P != 0
    data = [count_points(d) for d in range(1, NMAX+1)]
    counts = [None] + [n for n,_ in data]
    t = P + 1 - counts[1]
    assert t == -3 and t % P != 0  # ordinary criterion from elliptic-curve theory
    # Frobenius power sums, using the characteristic polynomial from N_1.
    trace = [2,t]
    for n in range(2,NMAX+1):
        trace.append(t*trace[-1] - P*trace[-2])
    assert counts[1:] == [P**n + 1 - trace[n] for n in range(1,NMAX+1)]

    # Z_E(T)=P_E(T)/((1-T)(1-5T)), P_E(T)=1+3T+5T².
    numerator = (1,-t,P)
    denominator = (1,-(P+1),P)
    z = [Q(1)]
    for n in range(1,NMAX+1):
        # Independent coefficients from log Z = sum N_n T^n/n.
        z.append(sum(Q(counts[k])*z[n-k] for k in range(1,n+1))/n)
    for n in range(NMAX+1):
        assert sum(denominator[k]*z[n-k] for k in range(min(2,n)+1)) == (
            numerator[n] if n <= 2 else 0)
    assert poly_eval(numerator,Q(1)) == counts[1] != 0
    assert poly_eval(numerator,Q(1,P)) == Q(counts[1],P) != 0
    assert t*t-4*P == -11  # distinct Frobenius roots, conjugate over C
    for x in (Q(1,2), Q(-2,3), Q(2), Q(3,7)):
        y = Q(1)/(P*x)
        assert P*x*x*poly_eval(numerator,y) == poly_eval(numerator,x)
        assert P*x*x*poly_eval(denominator,y) == poly_eval(denominator,x)
        assert poly_eval(numerator,y)/poly_eval(denominator,y) == (
            poly_eval(numerator,x)/poly_eval(denominator,x))

    # Closed-point counts B_d via N_n = sum_{d|n} d B_d.
    # For each primitive orbit length d log 5 the raw forward coefficient
    # is d log 5; the negative k-th return has extra 5^{-kd}.
    closed = [0]
    for n in range(1,NMAX+1):
        total = counts[n] - sum(d*closed[d] for d in range(1,n) if n%d == 0)
        b,r = divmod(total,n)
        assert r == 0 and b >= 0
        closed.append(b)
        plus = sum(d*closed[d] for d in range(1,n+1) if n%d == 0)
        minus = sum(Q(d*closed[d],P**n) for d in range(1,n+1) if n%d == 0)
        assert plus == counts[n] and minus == Q(counts[n],P**n)
        # divide out log 5; centering by exp(-t/2) gives equal positive
        # index masses, checked by signs and exact squares.
        assert Q(plus**2,P**n) == minus**2 * P**n
        assert plus > 0 and minus > 0

    print(f"PASS finite_field_curve: counts {counts[1:]}; traces {trace[1:]}; "
          f"closed points {closed[1:]}; zeta coefficients {[str(x) for x in z]}")
    print("Irreducible moduli (ascending coefficients):", [f for _,f in data])


if __name__ == "__main__":
    controls()
