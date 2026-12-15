"""Track exact records for six distinct labels in order of (total, a, b)."""

import argparse
from fractions import Fraction
from functools import lru_cache
import json
from math import prod

from check_companions import support
from companion_search import primitive, solve

if not __debug__:
    raise SystemExit("Run without -O to keep assertions enabled")

CUTOFFS = (16, 32, 64, 81, 100, 128, 192, 256)


@lru_cache(maxsize=None)
def primes(n):
    return frozenset(support(n))


def labels(a, b, d):
    return (a, b, d, a+b, b+d, a+b+d)


def delta(a, b, d):
    return prod(frozenset().union(*(primes(n) for n in labels(a, b, d))))


class Records:
    """Use exact rational g and g^8/Delta. Ties retain the first witness."""

    def __init__(self):
        self.count = 0
        self.best = [0, 0]
        self.leaders = [None, None]
        self.records = []
        self.checkpoints = []

    def observe(self, base, row):
        self.count += 1
        a, b, d = base
        x, y, z = row["witness"]
        assert min(x, y, z) > 0 and primitive(x, y, z)
        assert len(set(labels(*base))) == 6
        gap = Fraction(a*z-d*x, a*d)
        assert gap > 0 and str(gap) == row["end_gap"]
        # Check all original reuse conditions on the returned coordinates.
        for (i, j), (r, s) in zip(((a, b), (b, d), (a+b, d), (a, b+d)),
                                  ((x, y), (y, z), (x+y, z), (x, y+z))):
            rad = prod(primes(i) | primes(j) | primes(i+j))
            assert i*s > j*r
            assert rad*r % i == rad*s % j == rad*(r+s) % (i+j) == 0
        radical = delta(*base)
        values = (gap, gap**8 / radical)
        changes = [i for i in range(2) if values[i] > self.best[i]]
        if not changes:
            return
        idx = len(self.records)
        for i in changes:
            self.leaders[i] = idx
            self.best[i] = values[i]
        self.records.append(dict(total=sum(base), inputs=list(base), delta=radical,
                                 gap=str(gap), gap8_over_delta=str(values[1]),
                                 levels=list(row["levels"]), witness=list(row["witness"])))

    def checkpoint(self, total):
        if total in CUTOFFS:
            self.checkpoints.append(dict(total=total, distinct=self.count,
                                         max_gap=self.leaders[0], max_ratio=self.leaders[1]))

    def data(self):
        return dict(checkpoints=self.checkpoints, records=self.records)


def extend(result, start, limit):
    for f in range(start, limit+1):
        for a in range(1, f-1):
            for b in range(1, f-a):
                base = a, b, f-a-b
                if primitive(*base) and len(set(labels(*base))) == 6:
                    result.observe(base, solve(*base)["minimum_gap"])
        result.checkpoint(f)


def sweep(limit):
    result = Records()
    extend(result, 3, limit)
    return result.data()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--through", type=int, choices=CUTOFFS, default=max(CUTOFFS))
    args = parser.parse_args()
    print(json.dumps(sweep(args.through), indent=2))
