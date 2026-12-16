"""Integer and rational controls for the first-order determinant and gap."""

from fractions import Fraction as Q
from functools import lru_cache
from math import gcd, prod

if not __debug__:
    raise SystemExit("Run without -O to keep assertions enabled")


@lru_cache(None)
def factors(n):
    if n < 1:
        raise ValueError("factorization requires a positive integer")
    p = 2
    out = {}
    while p*p <= n:
        while n % p == 0:
            out[p] = out.get(p, 0) + 1
            n //= p
        p = 3 if p == 2 else p + 2
    if n > 1:
        out[n] = 1
    return out


def slope(n):
    return sum(m*(n//p) for p, m in factors(n).items())


def content(n):
    return prod(p**(m if m % p == 0 else m-1) for p, m in factors(n).items())


def local_class(n, h):
    return all((h - m*(n//p)) % p**m == 0 for p, m in factors(n).items())


def peaks(n, h):
    for p, m in factors(n).items():
        e = m if m % p == 0 else m-1
        if h % p**e or h % p**(e+1) == 0:
            return False
    return True


def check_classes():
    # Check the two predicates separately, including h outside the allowed class.
    cases = 0
    for n in range(1, 129):
        for h in range(2*n+1):
            cases += 1
            assert local_class(n, h) == ((h-slope(n)) % n == 0)
            if not h:
                assert peaks(n, h) == (n == 1)
                continue
            support_part = prod(p**factors(h).get(p, 0) for p in factors(n))
            assert peaks(n, h) == (support_part == gcd(n, slope(n)))
    return cases


def crt(conditions):
    """Combine coprime congruences and return the least positive solution."""
    x, step = 0, 1
    for n, target in conditions:
        x += step * ((target-x) * pow(step, -1, n) % n)
        step *= n
    return x or step


def target(a, b):
    c = a+b
    return crt([(a, -b*slope(a)), (b, a*slope(b)), (c, a*slope(c))])


@lru_cache(None)
def raw(p, d, delta):
    """Count the common 1 entries of the two actual return matrices."""
    size = p**(d+1)
    hits = sum((p*i) % size == (p*(i+delta)) % size for i in range(size))
    assert hits % p == 0
    return hits // p


def trace(n, u, v):
    return prod(raw(p, d, (v-u) % (p**d)) for p, d in factors(n).items())


def check_triples():
    triples = shifted = tests = mixed = largest = 0
    for c in range(2, 65):
        for a in range(1, c):
            b = c-a
            if gcd(a, b) != 1:
                continue
            triples += 1
            n = a*b*c
            d = prod(factors(n))
            m = n//d
            r = target(a, b)
            assert 0 < r <= n and r % m == 0
            assert gcd(r, n) == content(n) == gcd(slope(n), n)
            assert (r + target(b, a)) % n == 0

            # Recover the residue again by solving directly for y given x.
            x = slope(a) % a or a
            y0 = crt([(b, slope(b)), (c, slope(c)-x)])
            assert (a*y0-b*x-r) % n == 0
            y, rem = divmod(b*x+r, a)
            assert rem == 0 and y > 0
            sites = [(a, x), (b, y), (c, x+y)]
            assert all(local_class(v, h) for v, h in sites)
            j = next(j for j in range(1, 9**len(factors(n))+1)
                     if all(peaks(v, h+v*j) for v, h in sites))
            shifted += not all(peaks(v, h) for v, h in sites)
            largest = max(j, largest)
            assert a*(y+b*j) - b*(x+a*j) == r
            assert all(local_class(v, h+v*j) for v, h in sites)

            if c <= 12:
                for z in range(1, n+1):
                    tests += 1
                    # Determine x and y from the determinant without using the target.
                    u = (-z*pow(b, -1, a)) % a or a
                    v = (b*u+z)//a
                    accepts = local_class(a, u) and local_class(b, v) and local_class(c, u+v)
                    assert accepts == (z == r)
                    assert trace(n, a*v, b*u+r) == (n if accepts else 0)
                for z in {1, m, r, r+1, n, n+r}:
                    mixed += 1
                    assert sum(trace(n, z, m*j) for j in range(d)) == d*trace(m, z, 0)
    assert target(1, 5) == 11 and target(5, 1) == 19
    assert content(12) == 4 and content(72) == 12
    assert shifted > 0 and largest > 1
    return triples, shifted, largest, tests, mixed


def check_jumps():
    # Test in Z/(n(n+1)). No floating-point nearest-integer convention.
    count = 0
    cumulative = Q(0)
    for n in range(1, 4*9216):
        size = n*(n+1)
        r = (slope(n)*(n+1) - slope(n+1)*n) % size
        assert r == target(1, n) % size
        jump = 1000*min(r, size-r) > size
        diff = Q(slope(n), n) - Q(slope(n+1), n+1)
        assert jump == (abs(diff - round(diff)) > Q(1, 1000))
        count += jump
        cumulative += Q(slope(n), n)
        assert cumulative <= Q(49*n, 60)
        if (n+1) % 9216 == 0:
            assert count > (n+1)//9216
    return count


if __name__ == "__main__":
    classes = check_classes()
    total, need, step, checks, averages = check_triples()
    jumps = check_jumps()
    print(f"PASS jets: {classes} integer pairs, {total} ordered triples, {need} needed a shift, "
          f"largest first positive shift {step}, {checks} determinant tests, "
          f"{averages} averages, {jumps} large jumps on 1..36863")
