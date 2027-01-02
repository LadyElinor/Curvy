"""Rational normalization and coordinate quotient controls. No arithmetic API assumed."""
from fractions import Fraction as Q
from itertools import permutations
from math import factorial


def require(test, label):
    if not test:
        raise ValueError(label)


def normalization():
    counts = [0, 0]
    for m in range(1, 13):
        rate = Q(m, 7)
        for j in range(1, 9):
            width = Q(j, 3)
            for factor in (Q(1, 2), Q(1), Q(2)):
                ratio = factor / rate
                rank = ratio * rate * width
                require((rank == width) == (ratio == 1 / rate), 'rank test')
                counts[int(rank == width)] += 1
                for decrement in (0, width / 3, width):
                    child = rank - decrement * rate * ratio
                    require(child == (width - decrement) * factor, 'projection')
                    require((child == width - decrement) ==
                            (decrement == width or factor == 1), 'zero boundary')
    require(counts == [192, 96], 'normalization coverage')
    # An unnormalized witness at every index need not supply the normalized one.
    require(all(r * Q(2, r) != 1 for r in range(1, 101)), 'supply mutant')
    print('96 normalized, 192 wrong ratios, 864 child checks, 100 supply mutants')


def projection():
    # On coordinate subspaces the quotient kills exactly the kernel coordinates.
    # Compare representative independence to equality of the paired kernels.
    total = good = 0
    for n in range(1, 7):
        for d in range(n + 1):
            left = frozenset(range(d))
            right = frozenset(range(n-d, n))
            hits = 0
            for p in permutations(range(n)):
                mapped = frozenset(p[i] for i in left)
                # Image of zero and each killed basis vector must agree downstairs.
                descends = all((None if p[i] in right else p[i]) is None for i in left)
                require(descends == (mapped == right), 'kernel criterion')
                if descends:
                    survivors = [p[i] for i in range(d, n)]
                    require(sorted(survivors) == list(range(n-d)), 'induced bijection')
                    hits += 1
                else:
                    require(any(i in left and p[i] not in right for i in range(n)),
                            'missing witness to representative dependence')
                total += 1
            require(hits == factorial(d)*factorial(n-d), 'independent orbit count')
            good += hits
    print(f'{total} permutations with cuts, {good} descend, {total-good} fail at equal ranks')


if __name__ == '__main__':
    normalization()
    projection()
