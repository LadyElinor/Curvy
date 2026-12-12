"""Exact finite controls for the cohomology and support calculations."""

from itertools import combinations, product
from math import gcd, inf, isqrt


def factors(n):
    """Distinct prime divisors, using trial division on small inputs only."""
    p = 2
    while p <= isqrt(n):
        if n % p == 0:
            yield p
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        yield n


def v3(n):
    a = 0
    while n % 3 == 0:
        a += 1
        n //= 3
    return a


def order(x, q):
    assert gcd(x, q) == 1
    r, y = 1, x % q
    while y != 1:
        r += 1
        y = y * x % q
    return r


def witnesses():
    count = 0
    for a in range(1, 4):
        used = set()
        for k in range(5):
            r = 2**k * 3 ** (a - 1)
            if r > 12:
                continue
            x = 3**r
            primes = set(factors(x*x - x + 1))
            assert primes and not primes & used
            for q in primes:
                assert q > 3 and order(3, q) == 6*r
                assert v3(order(3, q)) == a
                count += 1
            used.update(primes)
    return count


def phases():
    # Model the residue of 3 as 3^h in Z/(d*3^h). Its roots are 1+t*d.
    # A character with kernel height h must also annihilate this residue.
    count = 0
    for q in range(5, 101, 2):
        if list(factors(q)) != [q]:
            continue
        d = order(3, q)
        a = v3(d)
        for h in range(a, 5):
            n = d * 3**h
            for j in range(4):
                exponent = d * 3 ** (h - a) * 2**j
                assert v3(exponent) == h and (3**h * exponent) % n == 0
                for t in range(3**h):
                    phase = (1 + t*d) * exponent % n
                    assert n // gcd(phase, n) == 3**a
                    count += 1
    return count


def branches():
    # At height h a root is labelled by k mod p^h. The principal depth
    # is the number of initial levels at which this label reduces to zero.
    def depth(p, h, k):
        return sum(k % p**m == 0 for m in range(1, h+1))

    count = 0
    for p in (3, 5, 7, 13):
        for h in range(4):
            for k in range(p**h):
                old = depth(p, h, k)
                for r in (2, 3, 5, 7, 13):
                    if r == p:
                        # Every possible lift has the same new powered label.
                        for lift in range(p):
                            assert depth(p, h+1, r*(k + lift*p**h)) == old + 1
                            count += 1
                    else:
                        assert depth(p, h, r*k) == old
                        count += 1
    return count


def arrays():
    # Check every component after summing, including all cross terms.
    # One finite cutoff stands for one dyadic slice. There may be one infinity.
    count = 0
    for size in range(2, 6):
        indices = range(size)
        c = {(p, q): (-1)**p * (11*p + q) for p, q in combinations(indices, 2)}

        def primitive(h):
            z = [0]*size
            for (p, q), b in c.items():
                z[q] += b * min(h[p], h[q]+1)
                z[p] -= b * min(h[p], h[q])
            return z

        for h in product((0, 1, 2, inf), repeat=size):
            if h.count(inf) > 1:
                continue
            z = primitive(h)
            rows = []
            for p in indices:
                after = list(h)
                after[p] += 1
                rows.append([y-x for x, y in zip(z, primitive(after))])
            for (p, q), b in c.items():
                assert rows[p][q] - rows[q][p] == b
                count += 1
    return count


def controls():
    data = {p: order(3, p) for p in (5, 7, 13, 19, 73)}
    assert data == {5: 4, 7: 6, 13: 3, 19: 18, 73: 12}
    for a, expected in ((1, [1, 1, 0, -1, -1, -2]), (2, [1, 1, 1, 1, 0, 0])):
        # Begin with cubing, then include the displayed primes in order.
        values = [1]
        for d in data.values():
            values.append(values[-1] - int(v3(d) == a))
        assert values == expected

    # A locally constant test on the central fiber depends on one finite
    # modulus. Return to that residue excludes a nonzero rational increment.
    count = 0
    for modulus in range(3, 102, 2):
        for p in data:
            if modulus % p:
                m = order(p, modulus)
                assert m > 0 and pow(p, m, modulus) == 1
                count += 1
    return count


def exhaustions():
    # Exercise the construction on the actual labels, counting the signed
    # contributions independently one phase order at a time.
    primes = [q for q in range(3, 5000, 2) if list(factors(q)) == [q]]
    label = {q: (0 if q == 3 else v3(order(3, q))) for q in primes}
    count = 0
    for targets in ([0]*12, [1]*12, [(-1)**n * n for n in range(12)]):
        used = set()
        top = 0
        for n, target in enumerate(targets):
            old = used.copy()
            used.update(q for q in primes if q <= n)
            top = max(top + 1, n, len(used) + target)
            deficit = top - target - sum(1 <= label[q] <= top for q in used)
            extra = [q for q in primes if q not in used and label[q] == 1]
            assert 0 <= deficit <= len(extra)
            used.update(extra[:deficit])
            assert old <= used and all(q in used for q in primes if q <= n)
            assert sum(1 - sum(label[q] == a for q in used)
                       for a in range(1, top + 1)) == target
            count += 1
    return count


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to keep assertions enabled")
    for test in (witnesses, phases, branches, arrays, controls, exhaustions):
        print(test.__name__, test())
