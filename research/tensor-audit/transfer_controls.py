"""Finite set controls for the metric and the order of quantifiers.

The rank on a coordinate subspace is its dimension divided by ambient
dimension. These checks do not build arithmetic bundles or a passage.
"""
from fractions import Fraction
from itertools import permutations


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def parity(g):
    return sum(g[i] > g[j] for i in range(3) for j in range(i+1, 3)) % 2


def distance(x, y, size):
    # Compute from the meet and compare with a second coordinate formula.
    d = Fraction(len(x) + len(y) - 2 * len(x & y), size)
    require(d == Fraction(len(x ^ y), size), "rank distance")
    return d


def sign_models():
    # Permute the six labels above the two sign classes. Equal marginal
    # ranks need not give equal cuts. Support, not just size, matters.
    group = list(permutations(range(3)))
    labels = tuple(map(parity, group))
    masks = range(4)
    def cut(a, m):
        return {j for j, b in enumerate(a) if m >> b & 1}
    histogram = [0]*4
    for perm in permutations(range(6)):
        alt = tuple(labels[k] for k in perm)
        for m in masks:
            a, b = cut(labels, m), cut(alt, m)
            require(len(a) == len(b), "marginal rank")
            d = distance(a, b, 6)
            require((d == 0) == (a == b), "separation")
            if m == 1:
                histogram[len(a - b)] += 1
    require(histogram == [36, 324, 324, 36], histogram)
    for n in range(1, 129):
        base = labels*n
        one = list(base)
        one[0], one[1] = one[1], one[0]
        for m in masks:
            a = cut(base, m)
            b = cut(one, m)
            c = cut(one[:6]*n, m)
            nontrivial = m in (1, 2)
            require(len(a) == len(b) == len(c), "size mismatch")
            require(distance(a,b,6*n) == Fraction(int(nontrivial), 3*n), "one swap")
            require(distance(a,c,6*n) == Fraction(int(nontrivial), 3), "repeated swap")
    return histogram


def widths():
    # Arithmetic of a one-coordinate Hop. Rational targets include integers.
    count = 0
    for den in range(1,33):
        for num in range(1,129):
            a = Fraction(num, den)
            width = (num // den + 1) + 1
            decrement = width-a
            require(0 <= decrement <= width and width-decrement == a, "hop")
            require(width+decrement != a and width-(width+a) < 0, "wrong sign")
            count += 1
    return count


def quantifiers():
    # Two sequences can each occur infinitely often without ever meeting.
    # For initial segments every fixed finite request is eventually covered.
    for n in range(1,129):
        stages = range(2*n)
        left = {k for k in stages if k % 2 == 0}
        right = set(stages)-left
        require(len(left) == len(right) == n and not left & right, "alternation")
        for f in range(n):
            for g in range(n):
                require({f, g} <= set(range(max(f,g)+1)), "fixed request")
        require(n not in range(n), "uniformity mutant")
        # One bad profile moves with the stage. Any fixed column stabilizes.
        require(all(sum(int(k == j) for k in stages) == 1 for j in stages), "columns")
        require(all(max(int(k == j) for j in stages) == 1 for k in stages), "rows")


if __name__ == "__main__":
    counts = sign_models()
    quantifiers()
    print("PASS 720 label permutations x 4 masks, histogram", counts,
          "128 sizes, single/repeated swaps and quantifier controls,", widths(), "widths")
