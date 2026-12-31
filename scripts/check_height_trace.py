"""Independent grid and infinite-spectrum controls. No cubic zeros are inputs."""
import cmath
from fractions import Fraction
from math import exp, pi
import sys

if not __debug__:
    sys.exit("Run without -O to keep assertions enabled")


def check_grid():
    # Place one zero at each of the first m candidates. Exactly one survives.
    for m in range(65):
        grid = [3 + Fraction(j, m+1) for j in range(m+1)]
        zeros = [(-1)**j * y for j, y in enumerate(grid[:-1])]
        safe = [t for t in grid if all(3*(m+1)*abs(t-abs(y)) >= 1 for y in zeros)]
        assert safe == grid[-1:]
        if m:
            assert not any(all(t != abs(y) for y in zeros) for t in grid[:-1])
        if m >= 2:
            assert all(3*(m+1)*abs(grid[1]-y) >= 1 for y in zeros)
            assert grid[1] not in safe


def bump(t):
    if abs(t) >= 3:
        return 0j
    return complex(1+t/4, .5+t*t/8)*exp(-1/(1-(t/3)**2))


def model(n, steps):
    # F(s)=cosh(s-1/2)^2. Compare vertical integrals of 2 tanh with
    # independently located zeros and the Poisson lattice sum in time.
    dt = 6/n
    ts = [-3+j*dt for j in range(1, n)]
    samples = [(t, dt*bump(t)) for t in ts]

    def transform(w):
        return sum(b*cmath.exp(w*t) for t, b in samples)

    def side(x):
        dy = pi/steps
        total = 0j
        for j in range(-64*steps, 64*steps):
            w = complex(x, (j+.5)*dy)
            total += 2*cmath.tanh(w)*transform(w)
        return total*dy/(2*pi)

    right, left = side(1), side(-1)
    residues = 2*sum(transform(1j*pi*(k+.5)) for k in range(-64, 64))
    exact = 4*(bump(0)-bump(-2)-bump(2))
    assert abs(right+left-exact) > .1  # wrong vertical orientation
    assert abs(residues/2-exact) > .1  # lost multiplicity
    assert abs(2*right-exact) > .1     # unjustified even-test shortcut
    return max(abs(right-left-exact), abs(residues-exact), abs(right-left-residues))


if __name__ == "__main__":
    check_grid()
    coarse, fine = model(512, 8), model(1024, 12)
    assert coarse < 1e-5 and fine < 1e-7, (coarse, fine)
    # A clear but poorly separated height can have a huge logarithmic derivative.
    assert abs(2*cmath.tanh(1j*(pi/2+1e-8))) > 1e8
    print(f"PASS height trace: 65 rational grids, 128 double zeros, "
          f"max discrepancies {coarse:.3g} / {fine:.3g}, mutants rejected")
