"""Exact finite controls for omitted returns and spectral selectors.
Not a model of the upstream infinite-dimensional energy axioms.
"""
from fractions import Fraction as Q
from itertools import product


def require(p, message):
    if not p:
        raise ValueError(message)


ID = (0, 1, 2)
TAU = (1, 0, 2)
CYCLE = (1, 2, 0)


def char_power(g, j):
    h = ID
    for _ in range(j):
        h = tuple(g[h[i]] for i in range(3))
    return sum(i == h[i] for i in range(3)) - 1


def coefficient(law, j):
    require(sum(law.values()) == 1 and min(law.values()) >= 0, "not a probability")
    return sum(w * Q(char_power(g, j), 2) for g, w in law.items())


def return_vector(laws, omitted, test, orient=True, correction=False):
    # Coefficients in the independent formal units primeWeight(p,j).
    # No logarithm or finite-height approximation is taken here.
    return tuple(
        Q(0) if p in omitted else -(Q(1, 2) if p == 229 and correction else coefficient(laws[p], j)) *
        (test.get((p, j, 1), 0) + (test.get((p, j, -1), 0) if orient else 0))
        for p in (2, 3, 229) for j in range(1, 5))


def omitted_control():
    base = {2: {TAU: Q(1)}, 3: {CYCLE: Q(1)},
            229: {ID: Q(1, 2), TAU: Q(1, 2)}}
    mutants = [{ID: Q(1)}, {TAU: Q(1)}, {CYCLE: Q(1)},
               {ID: Q(1, 3), TAU: Q(1, 3), CYCLE: Q(1, 3)}]
    powers = tuple(range(1, 5))
    # Artin averaging is over sigma * Frob^j, not (sigma * Frob)^j.
    # This example has residue degree one; Frob can be identity or tau.
    for frob, j in product((ID, TAU), range(1, 13)):
        fj = ID if frob == ID or j % 2 == 0 else TAU
        values = [char_power(tuple(s[fj[i]] for i in range(3)), 1) for s in (ID, TAU)]
        require(Q(sum(values), 4) == Q(1, 2), "Artin inertia average")
    # Every S3 element has sixth power identity, so no probability law can
    # produce the normalized ramified coefficient 1/2 at all repetitions.
    from itertools import permutations
    require(all(char_power(g, 6) == 2 for g in permutations(range(3))), "sixth power")
    require(coefficient(base[229], 2) == 1, "averaging powers mutant")
    require(all(coefficient(law, 6) == 1 for law in mutants+[base[229]]), "sixth return mutant")
    comparisons = restored = asymmetric = 0
    for law, j, p, vals in product(mutants, powers, (2, 3, 229), product((-1, 0, 1), repeat=2)):
        other = dict(base)  # copy retained labels
        other[229] = law
        test = {(p, j, 1): vals[0], (p, j, -1): vals[1]}
        require(return_vector(base, {229}, test) == return_vector(other, {229}, test),
                "omitted coefficient leaked")
        comparisons += 1
        restored += return_vector(base, set(), test, correction=True) != return_vector(other, set(), test)
        asymmetric += return_vector(base, set(), test, correction=True) != return_vector(base, set(), test, False, correction=True)
        if p == 229 and vals == (1, 1):
            require(return_vector(base, set(), test, correction=True)[8+j-1] == -1, "two oriented samples")
    require(comparisons == 432 and restored > 0 and asymmetric > 0, "blind control")
    # A changed retained label is visible on a one-sided test.
    changed = dict(base)
    changed[2] = {ID: Q(1)}
    test = {(2, 1, 1): 1}
    require(return_vector(base, {229}, test) != return_vector(changed, {229}, test),
            "retained mutation invisible")
    return comparisons, restored, asymmetric


def fourier_sq(f):
    a, b, c, d = map(Q, f)
    return ((a+b+c+d)**2/16, ((a-c)**2+(b-d)**2)/16,
            (a-b+c-d)**2/16, ((a-c)**2+(b-d)**2)/16)


def energy(w, f):
    return sum(a*b for a, b in zip(w, fourier_sq(f)))


def selector_control():
    # Nonnegative profiles select frequencies in a finite cyclic group.
    # The constant cushion contributes exactly w[0], not zero unless the gap holds.
    pair = (2, 1, 0, 1)
    single = (2, 0, 2, 0)
    constant = (1, 1, 1, 1)
    vals = (Q(0), Q(1), Q(3, 2), Q(2))
    cases = gap_fail = 0
    for zero, w1, w2 in product(vals, repeat=3):
        w = (zero, w1, w2, w1)
        require(energy(w, constant) == zero, "constant")
        require(energy(w, pair) - zero == w1/2, "pair selector")
        require(energy(w, single) - zero == w2, "single selector")
        require((energy(w, pair) == w1/2) == (zero == 0), "gap mutant")
        cases += 1
        gap_fail += zero != 0
    # Reflection is separate from equality of energies on real probes.
    w, v = (0, 1, 2, 2), (0, Q(3, 2), 2, Q(3, 2))
    for f in product(range(3), repeat=4):
        require(energy(w, f) == energy(v, f), "real probes detect reflected split")
    require(w != v, "reflection mutant is identical")
    require(Q(3, 2) >= 1 and Q(3, 2).denominator != 1 and
            Q(5, 2) >= 2 and Q(5, 2).denominator != 1, "lower bound is not integrality")
    return cases, gap_fail


def main():
    n, restored, orient = omitted_control()
    cases, gap = selector_control()
    print(f"PASS {n} omitted return probes; {restored} restored mutations, "
          f"{orient} lost-orientation mutations; {cases} selector laws, "
          f"{gap} nonzero-cushion controls; 24 inertia averages, sixth-power obstruction; 81 real probes, reflected split and fractional-mass mutants")


if __name__ == "__main__":
    main()
