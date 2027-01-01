"""Independent exact finite S3 controls; no Lean or numerical L-function input."""
from fractions import Fraction
from itertools import permutations


def require(test, message):
    if not test:
        raise ValueError(message)


def mul(a, b):
    return tuple(a[b[i]] for i in range(3))


e = (0, 1, 2)
G = tuple(permutations(range(3)))


def power(g, j):
    result = e
    for _ in range(j):
        result = mul(result, g)
    return result


def char(g):
    return sum(i == image for i, image in enumerate(g)) - 1


def average(H, f, j, divisor=None):
    return Fraction(sum(char(mul(sigma, power(f, j))) for sigma in H),
                    len(H) if divisor is None else divisor)


def contact_charge(H, p_order, divisor):
    # Formal coefficient multiplying log(p). Identity has zero contact;
    # outside inertia contact is zero. At tame nonidentity it is 1/e.
    require(p_order % 2 == 1, "tame formula not applicable")
    return sum(Fraction(char(e) - char(g), divisor) for g in H if g != e)


def shifts(c):
    return (Fraction(char(e) + char(c), 2), Fraction(char(e) - char(c), 2))


def main():
    pairs = outside = mutant = 0
    for tau in G:
        if tau == e or power(tau, 2) != e:
            continue
        H = (e, tau)
        require(set(mul(a, b) for a in H for b in H) == set(H), "inertia subgroup")
        for f in H:
            for j in range(1, 25):
                require(average(H, f, j) == 1, "inertia average")
                require(char(power(f, j)) != 1, "unaveraged Frobenius mutant")
                require(average(H, f, j, len(G)) != 1, "whole group denominator mutant")
                pairs += 1
        for f in G:
            if f not in H:
                require(average(H, f, 1) == Fraction(-1, 2), "residue-one control")
                outside += 1
        require(contact_charge(H, 229, len(H)) == 1, "conductor exponent")
        require(contact_charge(H, 229, 1) == 2, "unnormalized contact mutant")
        require(shifts(e) == (2, 0) and shifts(tau) == (1, 1), "archimedean control")
        mutant += 1
        try:
            contact_charge(H, 2, len(H))
        except ValueError:
            pass
        else:
            raise ValueError("wild prime accepted")
    require((pairs, outside, mutant) == (144, 12, 3), "incomplete coverage")
    print(f"PASS {pairs} repeated inertia averages, {outside} outside-inertia controls,"
          f" {mutant} tame/archimedean cases; unaveraged, denominator, contact,"
          " wild-characteristic and complex-conjugation mutants detected")


if __name__ == "__main__":
    main()
