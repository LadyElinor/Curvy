"""Independent finite checks of restriction, complements and the omitted prime."""
from collections import Counter
from itertools import permutations
from math import isqrt


def require(ok, why):
    if not ok:
        raise ValueError(why)


def sign(g):
    return (-1) ** sum(g[i] > g[j] for i in range(3) for j in range(i + 1, 3))


def inv(g):
    return tuple(g.index(i) for i in range(3))


def support_test():
    group = set(permutations(range(3)))
    quotient = {-1, 1}
    pull = lambda s: {g for g in group if sign(g) in s}
    for s in (set(), {-1}, {1}, quotient):
        target = pull(quotient - s)
        require(target == group - pull(s), "complement failed")
        require(target != pull(s), "omitted complement undetected")
        require({inv(g) for g in target} == target, "inversion visible in sign quotient")
    cycle = (1, 2, 0)
    require(inv(cycle) != cycle and sign(inv(cycle)) == sign(cycle), "orientation")
    require(len({g for g in group if g[0] == 0}) == 2, "point stabilizer")
    return group


def check_primes(group):
    # A separable cubic has 0, 1 or 3 roots according to its permutation type.
    # Check parity independently by Euler's criterion on its discriminant.
    counts = Counter()
    for p in range(2, 5001):
        if any(p % d == 0 for d in range(2, isqrt(p) + 1)):
            continue
        roots = [x for x in range(p) if (x**3 - 4*x + 1) % p == 0]
        repeated = [x for x in roots if (3*x*x - 4) % p == 0]
        if repeated:
            require(p == 229 and len(roots) == 2 and len(repeated) == 1, (p, roots))
            require(229 % p == 0, "ramification guard")
            counts["ramified"] += 1
            continue
        character = (-1 if 229 % 8 in (3, 5) else 1) if p == 2 else (
            1 if pow(229, (p-1)//2, p) == 1 else -1)
        matches = {g for g in group if sum(i == g[i] for i in range(3)) == len(roots)}
        require({sign(g) for g in matches} == {character}, (p, roots, character))
        counts[len(roots)] += 1
    require(counts == Counter({0: 222, 1: 339, 3: 107, "ramified": 1}), counts)
    print("PASS 4 masks, complement mutants, inversion blindness, primes", dict(counts))


if __name__ == "__main__":
    check_primes(support_test())
