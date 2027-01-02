"""Exact arithmetic and support tests. No model of an arithmetic bundle is assumed."""

from fractions import Fraction as Q
from itertools import product


def check(ok, detail):
    if not ok:
        raise ValueError(detail)


def bounds():
    # Work with normalized mass, moment and a synthetic height budget.
    # Compare the maximal admissible energy with the relaxed upper bound.
    tested = missed_scale = missed_rate = 0
    for w, r, mass, moment in product(range(1, 6), (Q(1, 3), Q(1), Q(5, 2)),
                                      range(1, 13), range(5)):
        c = Q(w, w + mass)
        check(0 < c < 1 and c * mass < w, 'strict fit')
        intercept = (w - c * mass) * c * moment
        budget = r * (intercept + 1)
        limit = (budget / r - intercept) / (c*c)
        relaxed = budget / (r*c*c)
        for candidate in (Q(0), limit / 2, limit, limit + 1):
            height = r * (intercept + c*c*candidate)
            check((height <= budget) == (candidate <= limit), 'threshold')
            if height <= budget:
                check(candidate <= relaxed, 'bound')
                missed_scale += candidate > budget / (r*c)
                missed_rate += candidate > budget / (c*c)
            tested += 1
        check((limit == relaxed) == (moment == 0), 'dropped affine term')
    check(missed_scale and missed_rate, 'ineffective mutation')
    # For the zero moment scalar model, E=n is finite for every n. It
    # exceeds n-1 and its required height budget at c=1/2 grows as n/4.
    for n in range(1, 129):
        check(4 * Q(n, 4) > n - 1, 'moving budget')
    print(tested, 'threshold cases;', missed_scale, 'scale and', missed_rate, 'rate mutants exposed')


def tails():
    # For the translated time window [-log b, log b] at y=log N,
    # support inclusion is exactly N <= b*p and p <= b*N.
    # A triangular bump in multiplicative coordinates has value one at p=N.
    def sample(p, n, center):
        ratio = Q(p, n) / center
        return max(0, 1 - 2*abs(ratio-1))

    tests = 0
    for b in (2, 3, 5, 7):
        for changed in ((229,), (2, 3, 229), (2, 3), ()):
            cutoff = b * max(changed, default=0)
            for n in range(1, 2*b*229 + 2):
                seen = [p for p in changed if n <= b*p and p <= b*n]
                if n > cutoff:
                    check(not seen, 'late correction')
                if changed and n == cutoff:
                    check(max(changed) in seen, 'closed endpoint')
                tests += 1
            # A moving test centered at log(229/N) sees 229 at every N.
            for n in (cutoff+1, cutoff+2, cutoff+100):
                if 229 in changed:
                    check(sample(229, n, 1) == 0 and sample(229, n, Q(229,n)) == 1,
                          'moving test defeats fixed-test cutoff')
    # On a window centered at prime p, put a correction at exactly p.
    # Choosing a new prime each time defeats a common cutoff over all edits.
    primes = (2, 3, 5, 7, 11, 229, 503, 1009)
    for n in (229, 503, 1009):
        edits = [p for p in primes if sample(p, n, 1)]
        check(n in edits and 2 not in edits, 'changing edit at fixed test')
    print(tests, 'support cases; fixed edits, endpoint and moving-test controls')


def ramification():
    # Eigenvalues of a reflection are +1 and -1. Average on the coset
    # anew at every power, and compare to powering the original two lifts.
    for lift, j in product((1, -1), range(1, 25)):
        average = Q(sum(1 + inertia*lift**j for inertia in (1, -1)), 2)
        wrong = Q(sum(1 + (inertia*lift)**j for inertia in (1, -1)), 2)
        check(average == 1 and (average != wrong) == (j % 2 == 0), 'inertia')
    print('48 inertia cases; wrong order detected on 24 even returns')


if __name__ == '__main__':
    bounds()
    tails()
    ramification()
