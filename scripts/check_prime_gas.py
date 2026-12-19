"""Exact finite Dirichlet-series controls; no floating point or zero lists.

Compare the truncated formal Dirichlet exponential of the prime-power log
with independently computed smooth-integer weights.  This is not a
numerical spectral approximation or a proof of an infinite analytic limit.
"""
from fractions import Fraction
from math import factorial, isqrt

if not __debug__:
    raise SystemExit("Run without -O to keep assertions enabled")


def is_prime(n):
    return n >= 2 and all(n % j for j in range(2, isqrt(n) + 1))


def prime_power_log(primes, beta, bound):
    assert beta >= 2 and bound >= 1
    assert len(set(primes)) == len(primes) and all(map(is_prime, primes))
    terms = {}
    for p in primes:
        n, k = p, 1
        while n <= bound:
            assert n not in terms  # distinct prime powers
            terms[n] = Fraction(1, k * n**beta)
            n *= p
            k += 1
    return terms


def convolve(a, b, bound):
    out = {}
    for i, x in a.items():
        for j, y in b.items():
            if i * j <= bound:
                out[i * j] = out.get(i * j, Fraction(0)) + x * y
    return out


def exp_dirichlet(log_terms, bound):
    """Formal exponential modulo all monomials indexed by n > bound."""
    assert 1 not in log_terms
    assert all(2 <= n <= bound for n in log_terms)
    power = {1: Fraction(1)}
    out = power.copy()
    # A product of j indices >= 2 is >= 2**j.
    for j in range(1, bound.bit_length()):
        power = convolve(power, log_terms, bound)
        for n, c in power.items():
            out[n] = out.get(n, Fraction(0)) + c / factorial(j)
    return out


def direct_smooth_weights(primes, beta, bound):
    # Direct divisibility test, independent of the formal Dirichlet series.
    out = {}
    for n in range(1, bound + 1):
        rest = n
        for p in primes:
            while rest % p == 0:
                rest //= p
        if rest == 1:
            out[n] = Fraction(1, n**beta)
    return out


def prime_power_witness(n, primes):
    for p in primes:
        r, k = n, 0
        while r % p == 0:
            r //= p
            k += 1
        if r == 1 and k > 0:
            return p, k
    return None


def ordinary_exp_coefficients(q, degree):
    """Independent truncated polynomial exp(sum_{k=1}^degree q^k z^k/k)."""
    log = {k: q**k / k for k in range(1, degree + 1)}
    power = [Fraction(1)] + [Fraction(0)] * degree
    result = power.copy()
    for j in range(1, degree + 1):
        next_power = [Fraction(0)] * (degree + 1)
        for i, x in enumerate(power):
            for k, y in log.items():
                if i + k <= degree:
                    next_power[i+k] += x * y
        power = next_power
        result = [x + y / factorial(j) for x, y in zip(result, power)]
    return result


def recurrence_coefficients(q, degree):
    """Rational E'=L'E recurrence matching the new Lean predicate."""
    c = [Fraction(1)]
    for n in range(degree):
        numerator = sum((c[n-j] * (q**(j+1) / (j+1)) * (j+1)
                         for j in range(n+1)), Fraction(0))
        c.append(numerator / (n+1))
    return c


def check_recurrence():
    # Negative, zero, and >=1 q check the *formal* claim, not probability.
    qs = (Fraction(0), Fraction(1), Fraction(-1), Fraction(1, 4),
          Fraction(1, 9), Fraction(2, 3), Fraction(-2, 5), Fraction(3, 2))
    cases = cells = 0
    for q in qs:
        for degree in (0, 1, 2, 3, 6, 9, 12):
            assert recurrence_coefficients(q, degree) == ordinary_exp_coefficients(q, degree)
            assert recurrence_coefficients(q, degree) == [q**k for k in range(degree+1)]
            cases += 1
            cells += degree+1
    return cases, cells


def main():
    prime_sets = ((), (2,), (3,), (2, 3), (2, 5, 7),
                  (3, 5, 11), (2, 3, 5, 7, 11), (101,))
    betas = (2, 3, 4, 7)
    bounds = (1, 2, 4, 6, 12, 32, 64, 100, 128)
    cases = cells = atoms = 0
    for primes in prime_sets:
        for beta in betas:
            z = Fraction(1)
            for p in primes:
                z /= (1 - Fraction(1, p**beta))
            for bound in bounds:
                terms = prime_power_log(primes, beta, bound)
                got = exp_dirichlet(terms, bound)
                direct = direct_smooth_weights(primes, beta, bound)
                assert got == direct
                # Weighted probability for the finite set of primes with
                # all repetition lengths allowed; no renormalization at bound.
                observed_mass = sum(got.values(), Fraction(0)) / z
                tail = 1 - observed_mass
                assert 0 <= tail <= Fraction(1, (beta - 1) * bound**(beta - 1)) / z
                for n in range(2, bound + 1):
                    witness = prime_power_witness(n, primes)
                    if witness is None:
                        assert n not in terms
                    else:
                        p, k = witness
                        # Formal log p factor omitted; multiplying the
                        # log coefficient by k is the log-derivative weight.
                        assert k * terms[n] == Fraction(1, n**beta)
                        assert n == p**k
                        atoms += 1
                cases += 1
                cells += bound
    # A mixed-prime number is a state but not a jump in the logarithm.
    terms = prime_power_log((2, 3), 2, 6)
    assert 6 not in terms and exp_dirichlet(terms, 6)[6] == Fraction(1, 36)
    assert terms[2] == Fraction(1, 4) and terms[4] == Fraction(1, 32)
    recurrence_cases, recurrence_cells = check_recurrence()
    print(f"PASS prime_gas: {cases} exact cases, {cells} coefficient cells, "
          f"{atoms} prime-power weight checks, exact mass tail bounds; "
          f"{recurrence_cases} recurrence cases, {recurrence_cells} recurrence coefficients")


if __name__ == "__main__":
    main()
