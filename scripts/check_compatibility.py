"""Bounded exact controls for finite gluing, inverse-image mass and averaging."""
from fractions import Fraction
from itertools import product
import sys

if not __debug__:
    raise SystemExit("Run without -O to keep assertions enabled")

BITS = tuple(product(range(2), repeat=3))
PAIRS = ((0, 1), (0, 2), (1, 2))

def compositions(total, count):
    if count == 1:
        yield (total,)
        return
    for x in range(total + 1):
        for remainder in compositions(total - x, count - 1):
            yield (x, *remainder)

def marginal(weights, i, j):
    return tuple(sum(w for b, w in zip(BITS, weights) if (b[i], b[j]) == ab)
                 for ab in product(range(2), repeat=2))

def controls():
    tables = 0
    for q in range(1, 5):
        opposite, equal = (0, q, q, 0), (q, 0, 0, q)
        assert (sum(opposite[:2]), sum(opposite[2:])) == (q, q)
        assert (opposite[0]+opposite[2], opposite[1]+opposite[3]) == (q, q)
        good = []
        for weights in compositions(2*q, len(BITS)):
            tables += 1
            ab, ac, bc = (marginal(weights, i, j) for i, j in PAIRS)
            assert (ab, ac, bc) != (opposite, opposite, opposite)
            if (ab, ac, bc) == (opposite, equal, opposite):
                good.append(weights)
        # The positive control is the two complementary words 010/101.
        assert good == [tuple(q if b in ((0,1,0), (1,0,1)) else 0 for b in BITS)]

    phase_cases = 0
    for r in range(0, 5):
        for j in range(0, 3):
            for m in range(1, 3):
                # Enumerate actual images of dyadic residue grids at bounded size.
                coarse, fine = 2**j, 2**(j+m)
                image = {tuple(2**m*x for x in word)
                         for word in product(range(coarse), repeat=r)}
                target = fine**r
                assert len(image) == coarse**r
                ratio = Fraction(len(image), target)
                assert ratio == Fraction(1, 2**(r*m))
                assert ratio / 2**m == Fraction(1, 2**((r+1)*m))
                phase_cases += 1
    # Equal one-coordinate marginals do not fix the joint law.
    for r in range(1, 7):
        all_words = list(product(range(2), repeat=r))
        product_zero = Fraction(1, len(all_words))
        diagonal = ((0,)*r, (1,)*r)
        for i in range(r):
            assert sum(w[i] == 0 for w in all_words)*2 == len(all_words)
            assert sum(w[i] == 0 for w in diagonal) == 1
        if r > 1:
            assert product_zero < Fraction(1, 2)

    # Every positive rational candidate is eventually above the bound.
    rational_cases = 0
    for a in range(1, 15):
        for b in range(1, 80):
            assert Fraction(a, b) > Fraction(1, 2**b)
            rational_cases += 1
    print(f"PASS compatibility: {tables} joint tables, {phase_cases} phase cases, "
          f"{rational_cases} rational exclusions, 6 marginal comparisons")

if __name__ == "__main__":
    controls()
