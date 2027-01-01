"""Independent exact finite probes of price normalization and anchor scope.

These finite vectors are not models of a tape, stage, HasHeightLaw or
IsSpectralEnergy. None of their scalar energies is asserted to be spectral.
"""
from fractions import Fraction as Q
from itertools import product


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def mass(f):
    return f[0] + f[1]


def moment(f):
    return 2*f[0] + 3*f[1]


def energy(f, q):
    x, y = f
    return q[0]*x*x + q[1]*y*y + q[2]*x*y


def term(f, w):
    return (w-mass(f))*moment(f)


def height(f, w, e):
    # Simulate just the scalar affine branch and the zero below threshold.
    return 0 if w <= mass(f) else None if e is None else term(f,w)+e


def to_real(e):
    return Q(0) if e is None else e


def controls():
    prices = errors = scaled_errors = raw_mutants = sign_mutants = slope_mutants = 0
    threshold_blind = 0
    law1, law2 = (Q(2),Q(3),Q(1)), (Q(1),Q(1),Q(2))
    vals = (Q(0),Q(1,3),Q(1),Q(2))
    for x,y,u,d,mu in product(vals,vals,(Q(1,2),Q(1),Q(5,2)),
                               (Q(1,3),Q(1),Q(3)),(Q(1),Q(2),Q(7,3))):
        f = (x,y)
        e,g = energy(f,law1),energy(f,law2)
        w = mass(f)+u
        z = w+d
        h,k = height(f,w,e),height(f,w,g)
        hz,kz = height(f,z,e),height(f,z,g)
        require(h-term(f,w)==hz-term(f,z)==e, "energy at width")
        require((h==k)==(e==g), "one-width equivalence")
        require((h+term(f,z)==kz+term(f,w))==(e==g), "cross-width equivalence")
        require(mu*h/mu==h, "normalizing multiplier")
        raw_mutants += mu*h != h
        sign_mutants += h+term(f,w)!=e
        prices += 1
        require(abs(h-k)==abs(e-g)==abs(hz-kz), "finite error")
        errors += 1
        # Both widths have the same slope, even when energies differ.
        require((hz-h)==(kz-k), "slope independence")
        slope_mutants += e!=g
        c = u/(mass(f)+u)
        cf = (c*x,c*y)
        require(mass(cf)<u, "strict scaled anchor")
        se,sg = energy(cf,law1),energy(cf,law2)
        require(se==c*c*e and sg==c*c*g, "quadratic homogeneous probe")
        discrepancy = abs(height(cf,u,se)-height(cf,u,sg))
        require(discrepancy==c*c*abs(e-g), "scaled error")
        require(discrepancy/(c*c)==abs(e-g), "inverse amplification")
        scaled_errors += 1
        require(height(f,mass(f),e)==height(f,mass(f),g)==0, "threshold branch")
        threshold_blind += e!=g
    require(raw_mutants and sign_mutants and slope_mutants and threshold_blind, "blind mutation")
    # One anchor width with only coordinate profiles has no mixed test.
    axes = 0
    for x in vals:
        for f in ((x,0),(0,x)):
            require(energy(f,(1,1,2))==energy(f,(1,1,0)), "axis agreement")
            axes += 1
    require(energy((1,1),(1,1,2))==4 and energy((1,1),(1,1,0))==2, "mixed probe")
    # toReal does not distinguish infinity from zero. Do not use it to
    # compare finite status, even if the affine term vanishes.
    require(height((0,0),1,None) is None and height((0,0),1,0)==0, "top vs zero")
    require(to_real(height((0,0),1,None))==to_real(height((0,0),1,0)), "top mutant")
    # Signed contact rectangle: a rank/height gap must pay the positive
    # local cross contact. The toy coefficients are rational weights.
    contacts = unpaid = wrong_sign = 0
    for a,b,c,d,w in product(vals,vals,vals,vals,(Q(1),Q(2),Q(7,3))):
        f,g = (a,b),(c,d)
        sup,inf = tuple(map(max,f,g)),tuple(map(min,f,g))
        B = lambda v: w*v[0]*v[1]
        fee = B(sup)+B(inf)-B(f)-B(g)
        require(fee>=0, "contact supermodularity")
        # Choose the exact saturation height in this toy test.
        H = lambda v: 10-B(v)
        require(all(H(v)>=0 for v in (sup,inf,f,g)), "nonnegative toy height")
        corrected = H(sup)+B(sup)+H(inf)+B(inf)-H(f)-B(f)-H(g)-B(g)
        require(corrected==0, "plus sign corrected height")
        if fee>0:
            unpaid += 1
            # Same toy contact but zero height defect cannot pay fee.
            require(B(sup)+B(inf)>B(f)+B(g), "unpaid contact mutant")
            require(-fee<=0 and fee>0, "wrong sign would admit unpaid contact")
            wrong_sign += 1
        contacts += 1
    require(unpaid and wrong_sign, "blind contact control")
    print(f"PASS {prices} affine probes, {errors} finite errors, {scaled_errors} scaled errors; "
          f"{raw_mutants} multiplier, {sign_mutants} subtraction sign, {slope_mutants} slope-only, "
          f"{threshold_blind} threshold mutants; {axes} axis probes, mixed 4/2, top/zero control; "
          f"{contacts} contact rectangles, {unpaid} unpaid, {wrong_sign} wrong-sign mutants")


if __name__ == "__main__":
    controls()
