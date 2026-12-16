"""Compare common and independent inner levels for three positive inputs."""

import argparse
from fractions import Fraction
from itertools import count
import json
from math import gcd


def radical(n):
    """Trial division for small positive labels."""
    result = 1
    p = 2
    while p*p <= n:
        if n % p == 0:
            result *= p
            while n % p == 0:
                n //= p
        p += 1
    return result*n


def primitive(x, y, z):
    return gcd(x, y) == gcd(y, z) == gcd(x+y, z) == gcd(x, y+z) == 1


def solve(a, b, d):
    """Minimize the end-to-end gap, then select a primitive witness."""
    if min(a, b, d) <= 0 or not primitive(a, b, d):
        raise ValueError("Expected positive a,b,d with coprime pairs (a,b), (b,d), (a+b,d), (a,b+d)")
    c, e, f = a+b, b+d, a+b+d
    labels = (a, b, c, d, e, f)
    radicals = tuple(map(radical, labels))
    ra, rb, rc, rd, re, _ = radicals
    A, B, C, D, E, F = (n//r for n, r in zip(labels, radicals))
    U, V, W, T = A*B*C, B*D*E, C*D*F, A*E*F
    P, alpha, beta = rb*F, A*rd, rc*E
    gamma, delta = C*re, ra*D

    def profile(k, l):
        # The reduced rows are integral when the first congruence holds.
        i, r = divmod(alpha*k+beta*l, P)
        j, s = divmod(gamma*k+delta*l, P)
        if r or s:
            raise ArithmeticError("Nonintegral outer level")
        return k*U, l*V, i*W, j*T

    def parity(values):
        return len({v % 2 for v in values}) == 1

    def score(k, l):
        return d*k*U + a*l*V

    def result(k, l):
        u, v, w, t = profile(k, l)
        if not parity((u, v, w, t)):
            raise ArithmeticError("Mixed determinant parity")
        x = (-u * pow(b, -1, a) - 1) % a + 1
        y, ry = divmod(b*x+u, a)
        z, rz = divmod(d*y+v, b)
        if ry or rz or c*z-d*(x+y) != w or a*(y+z)-e*x != t:
            raise ArithmeticError("Inconsistent determinant equations")
        # The joint sieve guarantees termination for a compatible profile.
        for j in count():
            X, Y, Z = x+j*a, y+j*b, z+j*d
            if primitive(X, Y, Z):
                return dict(levels=(k, l, w//W, t//T), determinants=(u, v, w, t),
                            witness=(X, Y, Z), shift=j,
                            first_gap=str(Fraction(u, a*b)),
                            end_gap=str(Fraction(Z, d)-Fraction(X, a)))

    period = P // gcd(P, alpha+beta)
    shared = period if parity(profile(period, period)) else 2*period
    best = (score(shared, shared), shared, shared)
    # Search.lean gives the 2P box. Since beta is a unit, each k leaves
    # only two possible positive l in that box. Ties use lexicographic order.
    slope = (-alpha*pow(beta, -1, P)) % P
    for k in range(1, 2*P+1):
        if score(k, 1) > best[0]:
            break
        first = slope*k % P or P
        for l in (first, first+P):
            candidate = (score(k, l), k, l)
            if candidate < best and parity(profile(k, l)):
                best = candidate
    return dict(inputs=(a, b, d), minima=(U, V, W, T), modulus=P,
                least_shared=result(shared, shared), minimum_gap=result(*best[1:]))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for label in ("a", "b", "d"):
        parser.add_argument(label, type=int)
    args = parser.parse_args()
    try:
        answer = solve(args.a, args.b, args.d)
    except ValueError as exc:
        parser.error(str(exc))
    print(json.dumps(answer, indent=2))


if __name__ == "__main__":
    main()
