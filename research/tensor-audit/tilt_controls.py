"""Independent finite exact controls for the actual tilt closure's inputs.

No arithmetic-category model, height pairing or spectral proof is simulated.
The laws below are finite rational atomic measures in total mass units.
"""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def mass(law):
    return sum(law.values())


def mean_total(law):
    return sum(x*w for x, w in law.items())


def call(law, t):
    return sum(w*max(x-t, 0) for x, w in law.items())


def conv(law, other):
    out = defaultdict(Q)
    for x, wx in law.items():
        for y, wy in other.items():
            out[x+y] += wx*wy
    return dict(out)


def gap(law, other):
    # Equal mass => constant gap below both supports, zero above both.
    # Piecewise linear => absolute maximum occurs at a support knot.
    require(mass(law) == mass(other), "unequal mass gap")
    return max(abs(call(law, t)-call(other, t)) for t in law.keys() | other.keys())


def shift(law, h):
    return {x+h: w for x, w in law.items()}


def road_controls():
    repeated = sum(len(set(v)) < len(v) for v in product(range(3), repeat=4))
    injective = sum(len(set(v)) == len(v) for v in product(range(4), repeat=4))
    require(repeated == 81 and injective == 24, "road injectivity")
    cases = raw_mutants = fixed_step_mutants = 0
    for n, c, variant in product(range(1, 13), (Q(1, 3), Q(2), Q(7, 2)), range(3)):
        weights = [Q(2+i+variant, 1+((i+variant) % 4)) for i in range(n)]
        local = [c/(n*w) for w in weights]
        require(sum(w*h for w, h in zip(weights, local)) == c, "weighted tilt budget")
        raw_mutants += sum(weights)*c/n != c
        require(n*(2*c/n)**2 == 4*c*c/n, "quadratic accumulation")
        fixed_step_mutants += n*(2*c)**2 != 4*c*c/n
        cases += 1
    require(raw_mutants and fixed_step_mutants, "blind road control")
    return repeated, injective, cases, raw_mutants, fixed_step_mutants


def joint_controls():
    # Three different shapes at each positive rank. Enumerate paired errors
    # and independent changes of the joint law. No fitted parameters.
    shapes = ({Q(-1): Q(1, 3), Q(2): Q(2, 3)},
              {Q(0): Q(1)}, {Q(-2): Q(1, 2), Q(3): Q(1, 2)})
    cases = probes = ignore_mass = ignore_joint = 0
    for m, n, left, right, left2, right2, h in product(
            (1, 2, 3), (1, 2, 3), range(3), range(3), range(3), range(3), (Q(0), Q(1, 2), Q(2))):
        mu, mup = ({x: m*w for x, w in shapes[k].items()} for k in (left, left2))
        nu, nup = ({x: n*w for x, w in shapes[k].items()} for k in (right, right2))
        exact, approximate = conv(mu, nu), conv(mup, nup)
        kappa = shift(approximate, h)
        a, b, d = gap(mu, mup), gap(nu, nup), gap(kappa, approximate)
        bound = d + mass(nu)*a + mass(mup)*b
        require(mass(exact) == m*n and mass(approximate) == m*n, "raw rank product")
        actual = gap(kappa, exact)
        require(actual <= bound, "uniform joint call bound")
        ignore_mass += actual > d+a+b
        ignore_joint += actual > mass(nu)*a+mass(mup)*b
        # Independent exact check at all knots and exterior controls.
        knots = sorted(kappa.keys() | exact.keys())
        for t in knots + [knots[0]-1, knots[-1]+1]:
            require(abs(call(kappa,t)-call(exact,t)) <= bound, "strike bound")
            probes += 1
        cases += 1
    require(ignore_mass > 0 and ignore_joint > 0, "mutants not detected")
    return cases, probes, ignore_mass, ignore_joint


def strike_controls():
    cases = 0
    for a in map(Q, range(-4, 5)):
        mu, nu = {a: Q(1), a+2: Q(1)}, {a+1: Q(2)}
        require(mass(mu) == mass(nu) and mean_total(mu) == mean_total(nu), "moments")
        for d in range(21):
            t = a-Q(d, 4)
            require(call(mu, t) == call(nu, t), "bounded strike equality")
            cases += 1
        require(call(mu,a+1) == 1 and call(nu,a+1) == 0, "unseen strike")
    # Marginal agreement does not supply the tensor/coupling hypothesis.
    base = {-1: Q(1), 1: Q(1)}
    independent = {(-1,-1): Q(1), (-1,1): Q(1), (1,-1): Q(1), (1,1): Q(1)}
    diagonal = {(-1,-1): Q(2), (1,1): Q(2)}
    anti = {(-1,1): Q(2), (1,-1): Q(2)}
    results = []
    for coupling in (independent, diagonal, anti):
        for axis in (0, 1):
            require({x: sum(w for z,w in coupling.items() if z[axis] == x)
                     for x in (-1,1)} == {x: 2*w for x,w in base.items()}, "marginal")
        law = defaultdict(Q)
        for (x,y), w in coupling.items():
            law[x+y] += w
        require(mass(law) == 4 and mean_total(law) == 0, "joint mass and mean")
        results.append(call(law, 0))
    require(results == [Q(2),Q(4),Q(0)], "coupling distinguishability")
    return cases


def main():
    r, i, w, mw, mh = road_controls()
    j, p, mm, mj = joint_controls()
    s = strike_controls()
    print(f"PASS {r} repeated-label roads, {i} injective permutations; {w} weighted budgets,"
          f" {mw} unweighted and {mh} fixed-step mutants; {j} joint laws, {p} strike probes,"
          f" {mm} missing-mass and {mj} missing-joint mutants; {s} bounded strikes;"
          " independent/diagonal/anti joint calls 2/4/0")


if __name__ == "__main__":
    main()
