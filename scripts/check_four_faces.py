"""Compare product returns, four congruences and the actual primitive search."""

from fractions import Fraction
from itertools import product
from math import gcd, prod

from check_joint_determinant import determinant
from companion_search import primitive, radical, solve

if not __debug__:
    raise SystemExit("Run without -O to keep assertions enabled")


def lcm(*values):
    """Use the same arithmetic on Python 3.8 and newer."""
    result = 1
    for value in values:
        result = result // gcd(result, value) * value
    return result


def blocks():
    """Enumerate the simultaneous transition on the full product."""
    polynomials = pairs = 0
    for p, depths in ((2, (1, 0)), (2, (1, 1)), (2, (2, 0)), (2, (0, 0, 0, 0)),
                      (2, (1, 2, 1, 0)), (3, (0, 0)), (3, (1, 0, 1, 0))):
        sizes = [p ** (d + 1) for d in depths]
        labels = list(product(*(range(m) for m in sizes)))
        indices = {x: i for i, x in enumerate(labels)}
        shifts = product(*(range(p**d) for d in depths))
        transitions = {}
        for u in shifts:
            row = tuple(indices[tuple(p * (a + b) % m for a, b, m in zip(x, u, sizes))]
                        for x in labels)
            transitions[u] = row
            power = tuple(range(len(labels)))
            for _ in range(5):
                power = tuple(row[i] for i in power)
                assert sum(i == j for i, j in enumerate(power)) == 1
        kernel = transitions[(0,) * len(depths)].count(0)
        assert kernel == p**len(depths)
        for u, v in product(transitions, repeat=2):
            a, b = transitions[u], transitions[v]
            overlap = sum(i == j for i, j in zip(a, b))
            expected = prod(p**d if (i - j) % (p**d) == 0 else 0
                            for i, j, d in zip(u, v, depths))
            assert overlap == kernel * expected
            if len(labels) <= 16:
                f = determinant(a, b)
                assert {ij: c for ij, c in f.items() if 0 in ij} == {
                    (0, 0): 1, (1, 0): -1, (0, 1): -1}
                assert 1 - f.get((1, 1), 0) == overlap
                polynomials += 1
            pairs += 1
    return pairs, polynomials


def check_diagram(a, b, d):
    c, e, f = a+b, b+d, a+b+d
    labels = (a, b, c, d, e, f)
    A, B, C, D, E, F = (n // radical(n) for n in labels)
    # Compute the four moduli directly from the four triples.
    totals = a*b*c, b*d*e, c*d*f, a*e*f
    moduli = tuple(n // radical(n) for n in totals)
    period = lcm(*moduli)
    effective = lcm(B, F) * lcm(C, E)
    assert period % effective == 0
    assert len({tuple(k*y % n for k, n in zip((a, d, d, a), moduli))
                for y in range(period)}) == effective

    def hits(x, y, z):
        dets = a*y-b*x, b*z-d*y, c*z-d*(x+y), a*(y+z)-e*x
        return all(t % n == 0 for t, n in zip(dets, moduli))

    def oriented(x, y, z):
        return 0 < x and 0 < y and 0 < z and b*x < a*y and d*y < b*z

    result = solve(a, b, d)
    assert tuple(result["minima"]) == moduli
    optimum = result["minimum_gap"]
    u, v, w = optimum["witness"]
    assert hits(u, v, w) and oriented(u, v, w) and primitive(u, v, w)
    gap = Fraction(optimum["end_gap"])
    assert gap == Fraction(w, d) - Fraction(u, a)
    # A successful witness and a family of legal probes check both outcomes.
    probes = {True}
    for y in (b+1, b+2):
        z = d*y*(1+y)*D*E*F+1
        assert oriented(1, y, z) and primitive(1, y, z)
        probes.add(hits(1, y, z))
    assert (len(probes) == 1) == (prod(moduli) == 1)

    endpoints = set(product(range(10), repeat=2))
    if (a, b, d) == (1, 8, 19):
        endpoints.update((1, z) for z in (25, 109, 112, 115))
    for x, z in endpoints:
        residues = [y for y in range(period) if hits(x, y, z)]
        passes = (x % A == z % D == 0 and (x+z) % gcd(B, F) == 0
                  and (x-z) % gcd(C, E) == 0)
        assert bool(residues) == passes, (a, b, d, x, z, passes, residues)
        if residues:
            assert residues == list(range(residues[0] % effective, period, effective))
            assert len(residues) == period // effective
        positive = [y for y in range(1, b*z)
                    if oriented(x, y, z) and hits(x, y, z)]
        accepted = [y for y in positive if primitive(x, y, z)]
        if accepted:
            assert passes and Fraction(z, d) - Fraction(x, a) >= gap
        if (a, b, d, x) == (1, 8, 19, 1):
            if z == 112:
                assert not residues and any((y-8) % 12 == (8*z-19*y) % 36 == 0
                                            for y in range(period))
            if z == 25:
                assert residues == [20] and not positive
            if z == 115:
                assert positive == [20] and not accepted
            if z == 109:
                assert residues == [8] and accepted == [44]
                assert primitive(1, 9, z) and oriented(1, 9, z) and not hits(1, 9, z)
    return len(endpoints)


def check():
    pairs, polys = blocks()
    diagrams = [q for q in product(range(1, 11), repeat=3) if primitive(*q)]
    diagrams.append((1, 8, 19))
    endpoints = sum(check_diagram(*q) for q in diagrams)
    assert pairs == 375 and polys == 38
    assert len(diagrams) == 204 and endpoints == 20404
    print(f"PASS four faces: {pairs} block pairs, {polys} full determinants, "
          f"{len(diagrams)} diagrams, {endpoints} endpoint pairs")


if __name__ == "__main__":
    check()
