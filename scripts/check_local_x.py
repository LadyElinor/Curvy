"""Independent finite checks for the local X fibre and isolated integrals."""

from fractions import Fraction as Q
from math import exp, log, sqrt

if not __debug__:
    raise SystemExit("Run without -O to keep assertions enabled")


def lift(f, x, p, digits):
    """Lift a simple root by trying every next digit."""
    assert f(x) % p == 0
    q = p
    for _ in range(1, digits):
        x, = (x + q*j for j in range(p) if f(x + q*j) % (p*q) == 0)
        q *= p
    return x


def contacts():
    count = 0
    # Work only with the flags visible in F_p. When p=5 the other
    # four flags require an extension. Lean treats the algebraic closure.
    for p in (5, 13, 17, 29, 37, 61, 73, 97):
        roots = [w for w in range(p) if pow(w, 6, p) == 1]
        assert len(roots) == (6 if p % 3 == 1 else 2)
        for m in (3, 4, 5, 6, 7):
            q = p**(m+2)
            for i0 in (j for j in range(p) if j*j % p == p-1):
                i = lift(lambda x: x*x+1, i0, p, m+2)
                for unit in (1, 2, p+1):
                    # (a,b,c) = (c-1,1,c), so the base is 1-c.
                    base = 1-unit*p**m
                    # Expanded equation in U, independently of the
                    # inverse fractional linear map checked below.
                    def cleared(u):
                        return ((1-base)*(u**12-6*u**6+1)
                                + 4*i*(1+base)*(u**3-u**9))

                    for root in roots:
                        w = lift(lambda x: x**6-1, root, p, m+2)
                        u = lift(cleared, root, p, m+2)
                        assert (u-w) % p**m == 0 and (u-w) % p**(m+1)
                        t = (u**3-i)*pow(u**3+i, -1, q) % q
                        assert (t**4-base) % q == 0
                        assert (t+i*w**3) % p**m == 0 and (t+i*w**3) % p**(m+1)
                        count += 1
    return count


def val(n, p):
    assert n != 0
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


def order(x, p):
    return val(x.numerator, p)-val(x.denominator, p)


def columns():
    # On rational coordinates use D(x)=x*v_p(x)/p. For T=p^h take
    # first coordinates of sizes |T|, |1/T| and solve x+s*y=0 exactly.
    count = 0
    for p in (5, 7, 11, 13):
        for m in range(3, 22):
            s = Q(p)**m
            for h in range(2*m+1):
                t = Q(p)**h
                y = Q(p)**max(-h, h-m)
                x = -s*y
                assert order(x, p) >= h and order(y, p) >= -h and not x+s*y
                first = min(order(t, p), order(s/t, p))
                seconds = []
                for dx, dy in ((0, 0), (t, 0), (0, 1/t), (t, -1/t)):
                    a = dx-x*order(x, p)/p
                    b = dy-y*order(y, p)/p
                    if a+s*b:
                        seconds.append(order(a+s*b, p))
                floor = m if m % p == 0 else m-1
                assert first+min(seconds) == min(2*h, floor, 2*m-2*h)
                count += 1
    return count


def integrate(f, a, b, tol=3e-12, depth=35):
    """Adaptive Simpson quadrature without supplying the two breakpoints."""
    mid = (a+b)/2
    coarse = (b-a)*(f(a)+4*f(mid)+f(b))/6
    fine = (b-a)*(f(a)+4*f((a+mid)/2)+2*f(mid)+4*f((mid+b)/2)+f(b))/12
    if depth == 0 or abs(fine-coarse) <= 15*tol:
        return fine+(fine-coarse)/15
    return (integrate(f, a, mid, tol/2, depth-1)
            + integrate(f, mid, b, tol/2, depth-1))


def means():
    # Flag charges from the Gram matrix. The independent closed form
    # uses eighth roots of rational numbers.
    k = (3/4)**0.125+(1/12)**0.125
    slope = (k-1)/6
    assert 0.1162793130 < slope < 0.1162793131
    results = {}
    for m in (3, 4, 5, 6, 7, 11, 17, 31):
        for d in (m-1, m):
            mean = 0
            for length_sq in (2/sqrt(3), 2*sqrt(3)):
                charge = log(length_sq)/2
                opt = sqrt(d*(2*m-d))*exp(-charge/2)/2

                def test(w):
                    def density(z):
                        return min(w*z, d, 2*m-w*z)/(z*z)
                    return (integrate(density, 1, 4)-charge*w)*2/3

                score = test(opt)
                assert test(opt*0.99) < score and test(opt*1.01) < score
                mean += 3*score/12
            expected = (k*sqrt(m*m-(m-d)**2)-m)/6
            assert abs(mean-expected) < 1e-10, (m, d, mean, expected)
            results[m, d] = mean
    assert 0.123634815 < results[5, 4]-results[4, 3] < 0.123634817
    assert 0.152218164 < results[5, 5]-results[4, 3] < 0.152218166
    assert 0.09253 < results[6, 5]-results[5, 5] < 0.09254 < slope
    for m in range(4, 1001):
        mean = (k*sqrt(m*m-1)-m)/6
        credit = 0.42916 + (m-4)*slope + 0.0000184 + 0.0073555*(m >= 5)
        assert mean >= credit
    return len(results)


if __name__ == "__main__":
    print(f"PASS local X: {contacts()} lifted marks, {columns()} kernel cases, "
          f"{means()} integrated means")
