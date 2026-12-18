# Prime gas, compound Poisson jumps and the Dirichlet exponential

## Analytic identity and domain

For beta > 1 put P(N=n)=n^(-beta)/zeta(beta), with X=log N, so E exp(itX)=zeta(beta-it)/zeta(beta). The Euler product and absolutely convergent log series give the continuous logarithm equal to zero at t=0:

    log E exp(itX) = sum_{p,k>=1} (p^(-k beta)/k)(exp(it k log p) - 1).

The jump measure nu has atoms p^(-k beta)/k at k log p. Its finite total mass is log zeta(beta); the compound Poisson interpretation is exact in this domain, and the kth repetition times its coefficient is p^(-k beta). Multiplying by the energy k log p yields (log p) p^(-k beta). This last weight matches the forward prime-power Laplace term already proved in [PacketPrimeTrace](../Curvy/PacketPrimeTrace.lean). Aoyama and Nakamura, [Proposition 1.7](https://doi.org/10.3836/tjm/1391177986), use the opposite Fourier sign; here X=+log N. No positivity or normalization of an analytically continued law, or identification with spectral geometry, is asserted at beta <= 1.

## Exact finite control

Let P be a finite set of primes, beta an integer >= 2 and B >= 1. Work with formal Dirichlet coefficients indexed by n <= B, multiplying via truncated Dirichlet convolution. The unit is the weight 1 at n=1. A log coefficient is p^(-k beta)/k at n=p^k for p in P and zero otherwise. It has no mass at 1. A product of j terms has index >= 2^j, so the exponential sum through floor(log2 B) is exactly finite. The single-prime formal identity exp(sum_{k>=1} z^k/k)=(1-z)^(-1) makes the coefficient at an integer n equal to n^(-beta) when all its prime divisors belong to P, zero otherwise. Uniqueness of prime factorization gives one choice of exponents.

The independent control enumerates all indices n<=B by stripping each allowed prime and compares them against the formal exponential calculated by direct Dirichlet convolutions. For the finite-prime probability law with all repetitions retained, Z_P=prod_{p in P}(1-p^(-beta))^-1, and the truncated recovered probability is sum_{n<=B} a_n / Z_P. Its omitted mass is nonnegative and at most B^(1-beta)/((beta-1) Z_P), by comparison with the full integer tail integral. No truncation-dependent renormalization. Mixed-prime states e.g. n=6 occur in the exponential, not the log measure. The log coefficient at 4 for beta=2 is 1/32, and after multiplying by repetition 2 the weight is 1/16 (before the common log 2 factor).

## Receipt

Run `python3 scripts/check_prime_gas.py`: 288 exact cases, 11,168 coefficient cells, 1,048 prime-power weight checks and exact mass tail bounds. Run with -O: expected nonzero refusal. The checks use Fraction, notfloating-point arithmetic. These regressions complement a written coefficient identity; the generalized Lean and infinite analytic proofs are pending. The new check will be run by scripts/verify.py, alongside the existing verification gates; no full repository build/replay claimed at this revision.
