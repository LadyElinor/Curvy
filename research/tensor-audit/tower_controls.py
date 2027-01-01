"""Exact finite controls for time-preserving character pullback.
These are finite distributions, not an implementation of upstream waves.
"""
from collections import defaultdict
from fractions import Fraction
from itertools import permutations, product


def require(test, message):
    if not test:
        raise ValueError(message)


G = tuple(permutations(range(3)))
TIMES = (-2, -1, 0, 1, 2)


def parity(g):
    return sum(g[i] > g[j] for i in range(3) for j in range(i + 1, 3)) % 2


def mul(a, b):
    return tuple(a[b[i]] for i in range(3))


def standard(g):
    return sum(g[i] == i for i in range(3)) - 1


def push(rows, time=lambda t: t, label=parity):
    result = defaultdict(Fraction)
    for (t, g), m in rows.items():
        result[time(t), label(g)] += m
    return dict(result)


def trace(rows, f, char):
    return sum(m * f[t] * char(g) for (t, g), m in rows.items())


def main():
    for a, b in product(G, repeat=2):
        require(parity(mul(a, b)) == (parity(a) + parity(b)) % 2, "quotient law")
    # Unequal rational masses avoid accidental symmetries in orientation tests.
    rows = {(t, g): Fraction(7 * i + 3 * j + 1, 11 + j)
            for i, t in enumerate(TIMES) for j, g in enumerate(G)}
    lower = push(rows)
    require(len(lower) == 10, "missing quotient labels")
    tested = reverse = collapsed = scaled = 0
    for values in product((-1, 0, 1), repeat=len(TIMES)):
        f = dict(zip(TIMES, values))
        for char in (lambda _: 1, lambda x: (-1) ** x):
            lhs = trace(rows, f, lambda g: char(parity(g)))
            require(lhs == trace(lower, f, char), "pullback trace")
            reverse += lhs != trace(push(rows, time=lambda t: -t), f, char)
            collapsed += lhs != trace(push(rows, time=lambda _: 0), f, char)
            scaled += lhs != trace({k: 3 * v for k, v in lower.items()}, f, char)
            tested += 1
    require(tested == 486 and min(reverse, collapsed, scaled) > 0,
            "mutant blind control")

    # Same lower trace for *every* quotient test, but different standard
    # character upstairs (identity versus a three-cycle, both even).
    e, a = (0, 1, 2), (1, 2, 0)
    left = {(1, e): Fraction(1)}
    right = {(1, a): Fraction(1)}
    require(push(left) == push(right), "quotient disagreement")
    f = {t: int(t == 1) for t in TIMES}
    require(trace(left, f, standard) == 2 and trace(right, f, standard) == -1,
            "twisted trace separation")

    # Origin shifts are invisible on tests vanishing at zero; a normalized
    # origin probe detects every nonzero shift exactly. Use signed rows because
    # an explicit formula is a distribution, not a positive measure.
    shifted = dict(lower)
    shifted[0, 0] += Fraction(5, 7)
    origin_cases = 0
    for values in product((-1, 0, 1), repeat=len(TIMES)):
        f = dict(zip(TIMES, values))
        defect = trace(shifted, f, lambda _: 1) - trace(lower, f, lambda _: 1)
        require(defect == Fraction(5, 7) * f[0], "origin defect")
        origin_cases += 1
    print(f"PASS 36 quotient-law checks, {tested} pullback tests, time-reversal mutants {reverse}, "
          f"collapsed-time mutants {collapsed}, fiber-scale mutants {scaled}; "
          f"equal quotient / distinct standard traces 2,-1; {origin_cases} origin tests")


if __name__ == "__main__":
    main()
