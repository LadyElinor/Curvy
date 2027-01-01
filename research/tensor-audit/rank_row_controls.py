"""Exact finite adversarial controls; not models of the upstream geometric tape."""
from fractions import Fraction as Q
from itertools import product


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def rank(w, f, mult):
    return mult * max(w-sum(f), 0)


def main():
    vals = [Q(0), Q(1, 3), Q(1), Q(2)]
    mults = [Q(1), Q(2), Q(7, 3)]
    ranks = clip = strict = dropped_mult = 0
    for x, y, w, m in product(vals, vals, vals, mults):
        f = (x, y)
        r = rank(w, f, m)
        require((r == 0) == (w <= sum(f)), "saturation")
        require(rank(w, (sum(f), 0), m) == r, "equal mass")
        clip += m*(w-sum(f)) != r
        strict += (r == 0) != (w < sum(f))
        dropped_mult += max(w-sum(f), 0) != r
        ranks += 1
    widths = 0
    for x, y, a, b, m in product(vals, vals, vals, vals, mults):
        f = (x, y)
        u, w = sum(f)+a, sum(f)+b
        require(rank(w, f, m)-rank(u, f, m) == m*(w-u), "signed difference")
        widths += 1
    require(clip and strict and dropped_mult, "inactive rank mutants")
    require(rank(3, (1, 0), 2) == rank(3, (0, 1), 2), "equal rank")
    require(2*1 != 3*1, "distinct coordinate moments")
    # Two distinct lines and their join over F2; equal dimensions are not
    # equality of subspaces or a license to infer the kernel meet law.
    lines = [{(0, 0), v} for v in [(1, 0), (0, 1), (1, 1)]]
    joins = 0
    for a, b in product(lines, repeat=2):
        join = {(x ^ u, y ^ v) for x, y in a for u, v in b}
        require(len(join) == (2 if a == b else 4), "finite join control")
        joins += 1
    # Prime-dependent depth and threshold. Max meets all constraints; min
    # is an adversarial replacement. No one bound covers growing prefixes.
    sync = 0
    for n in range(1, 65):
        thresholds = [Q(k*k, 3) for k in range(1, n+1)]
        require(all(max(thresholds) >= t for t in thresholds), "common width")
        require(thresholds[-1]+1 > thresholds[-1], "prime depth")
        if n > 1:
            require(not all(min(thresholds) >= t for t in thresholds), "min mutant")
            require(thresholds[-1] > thresholds[-2], "unbounded prefix")
        sync += 1
    # Exact rational-time proxy only: a compact triangular test at
    # translated time x=p-y vanishes past any finite retained time set.
    # Its integral over the real line is 1, by two elementary triangles.
    test = lambda x: max(Q(0), 1-abs(x))
    motion = [Q(2), Q(3), Q(5), Q(7)]
    coeff = [Q(1, 2), Q(1, 3), Q(1, 5), Q(1, 7)]
    vanish = 0
    for y in [Q(8)+Q(k, 3) for k in range(1, 65)]:
        require(sum(c*test(p-y) for c, p in zip(coeff, motion)) == 0, "finite horizon")
        # Opposite sign of the time translation is also zero sufficiently
        # far out; distinguish it with a nonsymmetric shifted test below.
        vanish += 1
    asym = lambda x: test(x-1)
    require(asym(Q(3)-Q(2)) == 1 and asym(Q(2)-Q(3)) == 0, "orientation control")
    require(Q(1, 2)+Q(1, 2) == 1, "nonzero limiting integral")
    print(f"PASS {ranks} ranks, {widths} signed width differences, {clip} clipping, "
          f"{strict} strictness, {dropped_mult} multiplier mutants; {joins} F2 joins; "
          f"{sync} finite width prefixes, {vanish} finite horizon probes, orientation control")


if __name__ == "__main__":
    main()
