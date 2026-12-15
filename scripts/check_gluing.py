"""Exact controls for the four sums in Curvy.Companions. Python 3.8+."""

from collections import Counter
import json
from pathlib import Path
from fractions import Fraction
from functools import lru_cache
from math import gcd, prod

from check_companions import strip, support
from companion_search import solve
from gap_records import CUTOFFS, Records, delta, extend, labels


@lru_cache(maxsize=None)
def radical(n):
    return prod(support(n))


def layer(n):
    return n // radical(n)


def edges(a, b, d):
    return ((a, b), (b, d), (a+b, d), (a, b+d))


def primitive(x, y, z):
    return all(gcd(i, j) == 1 for i, j in edges(x, y, z))


def minima(a, b, d):
    # Factor the four products separately, independent of the reduced formula.
    products = (i*j*(i+j) for i, j in edges(a, b, d))
    return tuple(layer(m) for m in products)


def translate(base, start, j):
    return tuple(x+j*a for x, a in zip(start, base))


def lift(base, profile):
    """Reconstruct directly from the strip and compare all four determinants."""
    a, b, d = base
    u, v, _, _ = profile
    x, y = strip(a, b, u)
    z, rem = divmod(d*y+v, b)
    if rem:
        return None
    if any(i*Y-j*X != m for (i, j), (X, Y), m in
           zip(edges(a, b, d), edges(x, y, z), profile)):
        return None
    return x, y, z


def check_lift(base, profile, start, expected):
    """A parity rejection can be certified by checking both shifts modulo 2."""
    if not expected:
        for j in (0, 1):
            assert any(i % 2 == k % 2 == 0 for i, k in edges(*translate(base, start, j)))
        return None
    # Test primitivity on the actual coordinates, independent of scalar offsets.
    # Bound the work even if a regression breaks a predicted witness.
    primes = set().union(*(support(m) for m in profile))
    for j in range(min(9**len(primes) + 1, 1000)):
        xyz = translate(base, start, j)
        if not primitive(*xyz):
            continue
        for (a, b), (x, y), m in zip(edges(*base), edges(*xyz), profile):
            assert a*y-b*x == m > 0
            d = radical(a*b*(a+b))
            assert d*x % a == d*y % b == d*(x+y) % (a+b) == 0
        return j
    raise AssertionError((base, profile, start))


def check_search(base, counts, bound, shared):
    a, b, d = base
    answer = solve(*base)
    U, V, W, T = minima(*base)
    assert answer["minima"] == (U, V, W, T)
    assert answer["least_shared"]["levels"][:2] == (shared, shared)
    for name in ("least_shared", "minimum_gap"):
        row = answer[name]
        xyz = row["witness"]
        assert primitive(*xyz)
        for (i, j), (x, y), m, step, level in zip(
                edges(*base), edges(*xyz), row["determinants"], (U, V, W, T), row["levels"]):
            assert i*y - j*x == m == level*step > 0
        x, y, z = xyz
        assert Fraction(row["first_gap"]) == Fraction(y, b) - Fraction(x, a)
        assert Fraction(row["end_gap"]) == Fraction(z, d) - Fraction(x, a)
    best = answer["minimum_gap"]
    cost = Fraction(best["end_gap"])
    common = Fraction(answer["least_shared"]["end_gap"])
    assert cost <= common
    counts["improved"] += int(cost < common)
    if a+b+d > 32:
        return best
    # Independent exhaustive search in the full positive residue box.
    # Compute both outer targets directly, with no modular inverse or pruning.
    options = []
    for k in range(1, bound+1):
        for l in range(1, bound+1):
            u, v = k*U, l*V
            i, r = divmod(d*u+(a+b)*v, b*W)
            j, s = divmod((b+d)*u+a*v, b*T)
            if not r and not s and len({m % 2 for m in (u, v, i*W, j*T)}) == 1:
                options.append((d*u + a*v, k, l))
    score, k, l = min(options)
    assert (k, l) == best["levels"][:2]
    assert cost == Fraction(score, a*b*d)
    counts["exhaustive"] += 1
    return best


def check_chain(base, counts):
    a, b, d = base
    c, e, f = a+b, b+d, a+b+d
    U, V, W, T = minima(*base)
    counts["chains"] += 1
    start = lift(base, (U, V, W, T))
    assert bool(start) == (b*W == d*U+c*V and b*T == e*U+a*V)
    if start:
        counts["balanced"] += 1
        if len({a, b, c, d, e, f}) == 6:
            counts["distinct"] += 1
        parity = len({i % 2 for i in (U, V, W, T)}) == 1
        j = check_lift(base, (U, V, W, T), start, parity)
        if j is not None:
            counts["primitive"] += 1
            counts["shifted"] += int(j > 0)
        else:
            twice = tuple(2*m for m in (U, V, W, T))
            check_lift(base, twice, lift(base, twice), True)

    P = radical(b)*layer(f)
    alpha, beta = layer(a)*radical(d), radical(c)*layer(e)
    gamma, delta = layer(c)*radical(e), radical(a)*layer(d)
    assert beta*gamma - alpha*delta == b*f
    assert gcd(alpha*beta*gamma*delta, P) == 1
    period = P // gcd(P, alpha+beta)
    basic = (period*U, period*V, period*(d*U+c*V)//b, period*(e*U+a*V)//b)
    factor = 1 if len({m % 2 for m in basic}) == 1 else 2
    counts["doubled"] += int(factor == 2)
    best = check_search(base, counts, 2*P, factor*period)
    for k, l in [(i, j) for i in range(1, 4) for j in range(1, 4)] + [
            (period, period), (2*period, 2*period)]:
        u, v = k*U, l*V
        w, rem1 = divmod(d*u+c*v, b)
        t, rem2 = divmod(e*u+a*v, b)
        ok = (alpha*k+beta*l) % P == 0
        assert ok == ((gamma*k+delta*l) % P == 0)
        assert ok == (rem1 == 0 and w % W == 0) == (rem2 == 0 and t % T == 0)
        parity = len({m % 2 for m in (u, v, w, t)}) == 1
        if k == l:
            assert (ok and parity) == (k % (factor*period) == 0)
        if ok:
            target = (u, v, w, t)
            start = lift(base, target)
            assert start
            check_lift(base, target, start, parity)
    return best


def separated_cases():
    # Form the four minima from the labels to avoid factoring giant products.
    for n in range(1, 15):
        Q = 4**n
        b = 2*Q-1
        base = (1, b, 3)
        B, E, F = map(layer, (b, b+3, b+4))
        U, V, W, T = B*Q, B*E, Q*F, E*F
        P = radical(b)*F
        shared = 2*(P // gcd(P, 3+2*E))
        assert b**3 <= 720*(shared*U)**2
        assert prod(set().union(*(support(i) for i in (2, 3, b, b+3, b+4)))) <= 120*b**3
        H = B*E*F
        flexible = (H*Q, H*(Q-2), H*Q, H*(Q+2))
        for k, l in ((shared, shared), (E*F, F*(Q-2))):
            assert (3*k+2*E*l) % P == l % 2 == 0
            u, v = k*U, l*V
            w, rw = divmod(3*u+(1+b)*v, b)
            t, rt = divmod((b+3)*u+v, b)
            assert rw == rt == w % W == t % T == 0
            profile = (u, v, w, t)
            assert all(m % 2 == 0 for m in profile)
            if k == E*F and l == F*(Q-2):
                assert profile == flexible and w-v == 2*H
            # Search without factoring the large determinants.
            start = lift(base, profile)
            assert start and any(primitive(*translate(base, start, j)) for j in range(1000))
        if H == 1:
            assert shared == 2*b
            assert lift(base, flexible) == (1, 3*Q-1, 5)
            assert primitive(1, 3*Q-1, 5)


def check_record(row):
    """Independently exhaust the entire positive triangle up to the recorded score."""
    a, b, d = base = row["inputs"]
    U, V, W, T = minima(*base)
    k, l, i, j = row["levels"]
    best = d*k*U + a*l*V
    assert Fraction(best, a*b*d) == Fraction(row["gap"])
    assert delta(*base) == row["delta"]
    assert all(level > 0 for level in row["levels"])
    assert primitive(*base) and primitive(*row["witness"])
    for (r, s), (x, y), m in zip(edges(*base), edges(*row["witness"]), (k*U, l*V, i*W, j*T)):
        assert r*y-s*x == m
    found = []
    for m in range(1, (best-a*V)//(d*U)+1):
        for n in range(1, (best-d*m*U)//(a*V)+1):
            u, v = m*U, n*V
            w, rw = divmod(d*u+(a+b)*v, b)
            t, rt = divmod((b+d)*u+a*v, b)
            if rw or rt or w % W or t % T:
                continue
            if len({value % 2 for value in (u, v, w, t)}) == 1:
                found.append((d*u+a*v, m, n))
    assert min(found) == (best, k, l)


def distinct_cases():
    for n in range(2, 15):
        t = 2**n
        base = t*t, 1, 2*t
        c, e, f = t*t+1, 2*t+1, (t+1)**2
        assert primitive(*base) and len(set(labels(*base))) == 6
        assert delta(*base) == radical(2*c*e*(t+1)) <= 24*t**4
        best = solve(*base)["minimum_gap"]
        u, v, w, _ = best["determinants"]
        h, r = divmod(2*u, t*t)
        j, s = divmod(v, t)
        assert r == s == 0 and min(h, j) > 0
        assert w == 2*t*u+c*v and w % (t+1) == (h+2*j) % (t+1) == 0
        gap = Fraction(best["end_gap"])
        assert gap == Fraction(h+j, 2) >= Fraction(t+2, 4)
        assert (4*gap == t+2) == (layer(c) == layer(e) == 1)
        assert primitive(*best["witness"]) and f == sum(base)
    # The fourth-root obstruction needs no factorization of these enormous inputs.
    for k in range(25):
        assert pow(2, 3**k, 3**(k+1)) == 3**(k+1)-1


def main():
    if not __debug__:
        raise SystemExit("Run without -O to keep assertions enabled")
    for invalid in ((0, 1, 1), (1, 1, 2), (2, 2, 3)):
        try:
            solve(*invalid)
        except ValueError:
            continue
        raise AssertionError(invalid)
    example = solve(1, 31, 3)
    assert example["least_shared"]["end_gap"] == "98/3"
    assert example["minimum_gap"]["witness"] == (1, 47, 5)
    assert example["minimum_gap"]["end_gap"] == "2/3"
    assert solve(1, 31, 1)["minimum_gap"]["end_gap"] == "16"
    assert solve(1, 63, 17)["minimum_gap"]["end_gap"] == "120/17"
    counts = Counter()
    results = Records()
    for f in range(3, 101):
        for a in range(1, f-1):
            for b in range(1, f-a):
                d = f-a-b
                if primitive(a, b, d):
                    row = check_chain((a, b, d), counts)
                    if len(set(labels(a, b, d))) == 6:
                        results.observe((a, b, d), row)
        results.checkpoint(f)
    assert counts == {"chains": 29691, "doubled": 14122, "improved": 22629,
                      "exhaustive": 1085, "balanced": 723, "distinct": 718,
                      "primitive": 388, "shifted": 207}, counts
    print(dict(counts))
    assert results.count == 28074
    extend(results, 101, max(CUTOFFS))
    fixture = Path(__file__).resolve().parents[1] / "docs" / "gap-records.json"
    assert results.data() == json.loads(fixture.read_text(encoding="utf-8"))
    assert results.count == 488518
    for row in results.records:
        check_record(row)
    print(f"PASS: {results.count} six-label diagrams, {len(results.records)} record certificates")
    distinct_cases()
    separated_cases()
    print("PASS: four-face compatibility, shared periods and flexible levels")


if __name__ == "__main__":
    main()
