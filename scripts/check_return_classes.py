"""Exact finite controls for the mixed trace and its arithmetic use."""

from functools import lru_cache
from itertools import product
from math import gcd, prod

from companion_search import radical, solve

if not __debug__:
    raise SystemExit("Run without -O to keep assertions enabled")


def factors(n):
    """List the prime and the full prime power, including exponent one."""
    p = 2
    while p * p <= n:
        q = 1
        while n % p == 0:
            n //= p
            q *= p
        if q > 1:
            yield p, q
        p += 1
    if n > 1:
        yield n, n


def rows(p, size, u):
    # Before the half-density scaling each row has one coefficient 1.
    return tuple(p * (i + u) % size for i in range(size))


def local_controls():
    pairs = 0
    for p, depth in ((2, 1), (2, 2), (2, 4), (3, 1), (3, 3), (5, 2)):
        size = p ** depth
        labels = range(size)
        t = rows(p, size, 0)
        kernel = [i for i in labels if t[i] == 0]
        boundaries = {(i, (i + k) % size) for i in labels for k in kernel}
        assert size * size == len(boundaries) * (size // p)
        gram = [[int(x == y) for y in t] for x in t]  # p times TTᵀ
        for i, j in product(labels, repeat=2):
            assert sum(a * b for a, b in zip(gram[i], gram[j])) == p * gram[i][j]
        # At (0,0) the two orders of composition differ by a factor of p.
        assert sum(gram[0][j] for j in labels if t[j] == 0) == p
        assert gram[t[0]][0] == 1
        for u in labels:
            shifted = rows(p, size, u)
            image = labels
            for _ in range(depth + 2):
                image = tuple(shifted[i] for i in image)
                assert sum(i == j for i, j in enumerate(image)) == 1
            for v in labels:
                hits = sum(i == j for i, j in zip(shifted, rows(p, size, v)))
                assert hits == (size if (u, v) in boundaries else 0)
                assert hits == (size if (v - u) % (size // p) == 0 else 0)
                pairs += 1
    return pairs


@lru_cache(maxsize=None)
def local_readout(p, q, u, v):
    hits = sum(i == j for i, j in zip(rows(p, q, u), rows(p, q, v)))
    value, remainder = divmod(hits, p)
    assert remainder == 0
    return value


def score(a, b, x, y):
    return prod(local_readout(p, q, b * x % q, a * y % q)
                for p, q in factors(a * b * (a + b)))


def reuses(a, b, x, y):
    d = radical(a * b * (a + b))
    return d * x % a == d * y % b == d * (x + y) % (a + b) == 0


def triples():
    count = 0
    for c in range(2, 41):
        for a in range(1, c):
            b = c - a
            if gcd(a, b) != 1:
                continue
            n = a * b * c
            m = n // radical(n)
            for x, y in product(range(1, 7), repeat=2):
                value = score(a, b, x, y)
                assert value == (m if reuses(a, b, x, y) else 0)
                assert value == (m if (a*y - b*x) % m == 0 else 0)
                count += 1
    return count


def faces(a, b, d):
    return ((a, b), (b, d), (a + b, d), (a, b + d))


def joint(inputs, marks):
    return prod(score(a, b, x, y) for (a, b), (x, y) in zip(faces(*inputs), faces(*marks)))


def direct_tensor(inputs, marks):
    # Visit the full tensor basis without factoring the trace into local traces.
    blocks = [(p, q, b*x, a*y) for (a, b), (x, y) in zip(faces(*inputs), faces(*marks))
              for p, q in factors(a*b*(a+b))]
    hits = 0
    for row in product(*(range(q) for _, q, _, _ in blocks)):
        if all((p * (i + u)) % q == (p * (i + v)) % q
               for i, (p, q, u, v) in zip(row, blocks)):
            hits += 1
    value, remainder = divmod(hits, prod(p for p, _, _, _ in blocks))
    assert remainder == 0
    return value


def diagrams():
    count = 0
    for inputs in product(range(1, 9), repeat=3):
        if any(gcd(a, b) != 1 for a, b in faces(*inputs)):
            continue
        for marks in product(range(1, 6), repeat=3):
            pairs = list(zip(faces(*inputs), faces(*marks)))
            allowed = all(reuses(a, b, x, y) for (a, b), (x, y) in pairs)
            assert bool(joint(inputs, marks)) == allowed
            count += 1
    for marks in ((1, 5, 3), (1, 4, 3)):
        value = direct_tensor((1, 3, 1), marks)
        assert value == joint((1, 3, 1), marks)
        assert value == (16 if marks[1] == 5 else 0)
    return count


def repeated():
    count = 0
    for p, stop in ((2, 10), (3, 6), (5, 4)):
        for n in range(1, stop + 1):
            b = p**n - 1
            inputs = (1, b, 1)
            best = solve(*inputs)["minimum_gap"]
            x, y, z = best["witness"]
            assert joint(inputs, (x, y, z)) > 0
            assert 0 < b*x < y < b*z
            assert (z-x) % (p**(n-1)) == 0
            delta = radical(b * (b+1)**2 * (b+2))
            assert delta < p**3 * (z-x)**2
            count += 1
    best = solve(1, 31, 1)["minimum_gap"]
    assert best["witness"] == (1, 47, 17)
    assert best["levels"] == (1, 30, 31, 2)
    assert best["end_gap"] == "16"
    return count


if __name__ == "__main__":
    totals = local_controls(), triples(), diagrams(), repeated()
    print("PASS mixed returns, triple assignments, diagrams, repeated optima", *totals)
