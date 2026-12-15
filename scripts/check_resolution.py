"""Enumerate refinements, quotient rings and support without factoring the input."""

from itertools import product
from math import gcd, prod

from check_return_classes import local_readout

if not __debug__:
    raise SystemExit("Run without -O to keep assertions enabled")


def refinements():
    count = 0
    for p, d in ((2, 0), (2, 1), (2, 2), (3, 0), (3, 1), (5, 0)):
        n = p ** (d + 1)
        for k in (0, 1, 2):
            size = n * p**k
            for u, v in product(range(n), repeat=2):
                lifts = [local_readout(p, size, u, v + j * (n // p)) for j in range(p**k)]
                coarse = local_readout(p, n, u, v)
                assert sum(lifts) == p**k * coarse
                assert sum(x != 0 for x in lifts) == int(coarse != 0)
                count += 1
    assert count == 597
    return count


def quotient(p, k, number):
    """Partition Z/(p^k) into cosets of the image of multiplication by number."""
    n = p**k
    ideal = {number * i % n for i in range(n)}
    labels = {}
    order = 0
    for x in range(n):
        if x in labels:
            continue
        for a in ideal:
            labels[(x + a) % n] = order
        order += 1
    assert order == gcd(n, number)
    assert len(labels) == n == order * len(ideal)
    for x in range(n):
        assert labels[x] == x % order
        for u in (0, 1, 8, 20):
            assert labels[p * (x + u) % n] == p * (labels[x] + u) % order
    return order


def support():
    primes = (2, 3, 5, 7)
    cases = 0
    for number in (1, 2, 6, 8, 9, 25, 27, 72, 81, 144, 343):
        for p in primes:
            sizes = [quotient(p, k, number) for k in range(5)]
            assert (sizes[1] > 1) == (number % p == 0)
            for k in range(4):
                if sizes[k] == sizes[k + 1]:
                    assert all(size == sizes[k] for size in sizes[k:])
            cases += len(sizes)
    assert cases == 220
    return cases


def check_triple():
    for k in (3, 4):
        sizes = {p: quotient(p, k, 72) for p in (2, 3, 5, 7)}
        assert sizes == {2: 8, 3: 9, 5: 1, 7: 1}
        for u, v, target in ((8, 20, 12), (8, 9, 0)):
            for support_set in ((2, 3), (7, 3, 2), (3, 5, 2, 7)):
                assert prod(1 if sizes[p] == 1 else local_readout(p, sizes[p], u, v)
                            for p in support_set) == target
    # At a cap below stabilization the coincident score is too small.
    assert prod(local_readout(p, quotient(p, 2, 72), 8, 20) for p in (2, 3)) == 6


if __name__ == "__main__":
    matches = refinements()
    rings = support()
    check_triple()
    print(f"PASS resolution: {matches} lift tests, {rings} quotient rings, 1 + 8 = 9")
