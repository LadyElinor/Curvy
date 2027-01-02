"""Finite Fourier and height fixtures. No arithmetic base or zeta data assumed."""
from fractions import Fraction as Q
from itertools import product


def require(ok, tag):
    if not ok:
        raise ValueError(tag)


# DFT of a nonnegative profile on C4 x C4 with normalized spatial Haar.
# An independent autocorrelation uses the integer cosine table.
def square(a, k, t):
    s = sum(v * (1j ** ((t*x - k*y) % 4)) for x, y, v in a)
    return Q(int(s.real)**2 + int(s.imag)**2, 16)


def corr(a, k, t):
    return Q(sum(v*w*(1, 0, -1, 0)[(t*(x-u) - k*(y-z)) % 4]
                 for x, y, v in a for u, z, w in a), 16)


def fourier():
    mismatch = strict = sharp = checks = 0
    # Normalized d M / (2 pi). A non-real pair at zero can have unit mass.
    support = [(0, 0), (2, 0), (1, 0), (3, 0), (1, 1), (3, -1), (0, -1)]
    floor = [2, 2, 1, 1, 1, 1, 1]
    for b in product(range(3), repeat=4):
        a = list(zip((0, 1, 1, 3), (0, 1, 2, 0), b))
        for k, t in product(range(4), repeat=2):
            v = square(a, k, t)
            require(v == corr(a, k, t) == square(a, -k, -t), "dual reflection")
            mismatch += v != square(a, k, -t)
        values = [corr(a, k, t) for k, t in support]
        total = sum(x*y for x, y in zip(values, floor)) / 2
        for subset in product((0, 1), repeat=len(support)):
            amount = sum(square(a, k, t) * (2 if t == 0 and k % 2 == 0 else 1)
                         for (k, t), take in zip(support, subset) if take) / 2
            require(amount <= total, "subset")
            checks += 1
            sharp += amount == total
            strict += amount < total
        if all(b):
            require(total > 0 and 2*total > total, "missing half")
            require(total - values[0]/2 < total, "central equality")
            require(total + values[0] > total, "duplicate center")
    require(mismatch and strict and sharp, "coverage")
    # At dim=2, mass/(2 pi)=3/4 gives normalized mass 3/2.
    # It clears the ordinary floor but supplies no integral multiplicity.
    mass = 2*Q(3, 4)
    require(mass >= 1 and mass.denominator > 1 and mass < 2, "integrality")
    require(square([(0, 0, 1), (1, 1, 1)], 1, 1) == Q(1, 4)
            and square([(0, 0, 1), (1, 1, 1)], 1, -1) == 0, "orientation")
    print(f"{checks} subset bounds, {sharp} sharp, {strict} strict, {mismatch} single flips detected")


def scalar():
    # Synthetic symmetric orders, with missing atoms and a repeated zero.
    # The support and its order function are distinct finite inputs.
    orders = {-3: 2, -1: 1, 1: 1, 3: 2}
    checks = missed = overlap = 0
    for b in product(range(3), repeat=4):
        a = list(zip((0, 1, 2, 3), (1, 0, 0, 2), b))
        full = sum(orders[t]*corr(a, 0, t) for t in orders) / 2
        for bits in product((0, 1), repeat=7):
            s = [t for t, on in zip(range(-3, 4), bits) if on]
            cost = sum(orders.get(t, 0)*square(a, 0, t) for t in s) / 2
            raw = sum(square(a, 0, t) for t in s if t in orders) / 2
            require(0 <= raw <= cost <= full, "line test")
            require(-2*cost == sum(-orders[t]*corr(a, 0, t) for t in orders if t in s),
                    "degree-one sign")
            overlap += raw + cost > full
            missed += raw != cost
            checks += 1
    require(missed and overlap, "discarded multiplicity or double count")
    print(f"{checks} scalar sums, {missed} multiplicity losses, {overlap} invalid additions")


def prices():
    bad = dict.fromkeys(("rate", "scale", "moment", "order"), 0)
    skipped = checks = 0
    for r, w, m, u, e, c in product((Q(2, 3), Q(3), Q(1)), (2, 5), range(5),
                                    range(4), range(5), (Q(0), Q(1, 3), Q(1), Q(2))):
        if c <= 0 or c*m >= w:
            skipped += 1
            continue
        # Expand H(c) as a polynomial independently of the readout.
        height = r*w*u*c + r*(e - m*u)*c*c
        correction = (w - c*m)*(c*u)
        def read(rate, scale, term):
            return max(height/rate - term, 0) / scale
        require(read(r, c*c, correction) == e, "readout")
        bad["rate"] += read(1, c*c, correction) != e
        bad["scale"] += read(r, c, correction) != e
        bad["moment"] += read(r, c*c, (w-c*m)*u) != e
        bad["order"] += max(height - correction, 0)/(r*c*c) != e
        checks += 1
    require(skipped and all(bad.values()), "mutant coverage")
    print(f"{checks} fitted readings, {skipped} excluded, detected errors {bad}")


if __name__ == "__main__":
    fourier()
    scalar()
    prices()
