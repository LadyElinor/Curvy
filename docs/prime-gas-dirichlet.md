# Prime gas, compound Poisson jumps and the Dirichlet exponential

## Analytic identity and domain

For beta > 1 put P(N=n)=n^(-beta)/zeta(beta), with X=log N, so E exp(itX)=zeta(beta-it)/zeta(beta). The Euler product and absolutely convergent log series give the continuous logarithm equal to zero at t=0:

    log E exp(itX) = sum_{p,k>=1} (p^(-k beta)/k)(exp(it k log p) - 1).

The jump measure nu has atoms p^(-k beta)/k at k log p. Its finite total mass is log zeta(beta); the compound Poisson interpretation is exact in this domain, and the kth repetition times its coefficient is p^(-k beta). Multiplying by the energy k log p yields (log p) p^(-k beta). This last weight matches the forward prime-power Laplace term already proved in [PacketPrimeTrace](../Curvy/PacketPrimeTrace.lean). Aoyama and Nakamura, [Proposition 1.7](https://doi.org/10.3836/tjm/1391177986), use the opposite Fourier sign; here X=+log N. No positivity or normalization of an analytically continued law, or identification with spectral geometry, is asserted at beta <= 1.

## Exact finite control

Let P be a finite set of primes, beta an integer >= 2 and B >= 1. Work with formal Dirichlet coefficients indexed by n <= B, multiplying via truncated Dirichlet convolution. The unit is the weight 1 at n=1. A log coefficient is p^(-k beta)/k at n=p^k for p in P and zero otherwise. It has no mass at 1. A product of j terms has index >= 2^j, so the exponential sum through floor(log2 B) is exactly finite. The single-prime formal identity exp(sum_{k>=1} z^k/k)=(1-z)^(-1) makes the coefficient at an integer n equal to n^(-beta) when all its prime divisors belong to P, zero otherwise. Uniqueness of prime factorization gives one choice of exponents.

The independent control enumerates all indices n<=B by stripping each allowed prime and compares them against the formal exponential calculated by direct Dirichlet convolutions. For the finite-prime probability law with all repetitions retained, Z_P=prod_{p in P}(1-p^(-beta))^-1, and the truncated recovered probability is sum_{n<=B} a_n / Z_P. Its omitted mass is nonnegative and at most B^(1-beta)/((beta-1) Z_P), by comparison with the full integer tail integral. No truncation-dependent renormalization. Mixed-prime states e.g. n=6 occur in the exponential, not the log measure. The log coefficient at 4 for beta=2 is 1/32, and after multiplying by repetition 2 the weight is 1/16 (before the common log 2 factor).

## Receipt

Run `python3 scripts/check_prime_gas.py`: 288 exact cases, 11,168 coefficient cells, 1,048 prime-power weight checks and exact mass tail bounds. Run with -O: expected nonzero refusal. The checks use Fraction, not floating-point arithmetic. These regressions complement a written coefficient identity; the original finite regression is preserved and expanded below. The generalized analytic formalization is separate.

## Checked single-prime recurrence (2026-12-18)

Use a formal indeterminate z and a rational parameter q (in the arithmetic
application q=p^(-beta) for integer beta>=2). Let

    L(z) = sum_{j>=0} q^(j+1)/(j+1) z^(j+1)
    E(z) = sum_{n>=0} c_n z^n, c_0=1.

In the rational formal power-series ring, differentiation and coefficient
multiplication in E'=L'E give

    (n+1)c_(n+1) = sum_{j=0}^n c_(n-j) (j+1) [q^(j+1)/(j+1)].

Over the rationals this determines each new coefficient from earlier ones.
Substitution c_i=q^i makes every summand q^(n+1); there are n+1 terms, so
the sequence satisfies the recurrence. Formal exp(L) is defined
coefficientwise (L has zero constant term); differentiating the formal
exponential gives E'=L'E and E(0)=1, proving the claimed geometric identity.
This argument includes q=0 (and arbitrary signed q), with no convergence
premise. For multiple distinct primes, formal multiplicative convolution
of those geometric factors and unique prime factorization recover the
smooth-integer coefficients. That multiplicative step was tested in the
original Python control.

[PrimeGasRecurrence.lean](../Curvy/PrimeGasRecurrence.lean) proves a
finite-sum predicate for the displayed recurrence, not a formal-series
library theorem or an analytic identity. Its general rational results are:

- `repetition_weight`: multiplying a positive repetition's log weight
  by its repetition index recovers q^(j+1).
- `geometric_satisfies`: the geometric coefficient sequence satisfies
  the entire recurrence for every rational q.
- `expRec_unique`, `expRec_iff`: a normalized rational sequence
  satisfies the recurrence if and only if its coefficients are geometric.
  Uniqueness uses strong induction and cancellation of the nonzero
  natural-number coefficient, not division by q.

This supplies an exact mathematical compatibility test for each local
Euler factor. The translation from the formal power-series derivative
to the finite-sum predicate above is stated as a written coefficient
calculation; it is not itself formalized in Lean.

## Analytic convergence and comparison boundaries (written proof)

Fix real beta>1, and use the injective indexing of prime powers n=p^k
(k>=1). Define the finite positive jump measure on every finite truncation
by atoms p^(-k beta)/k at x=k log p. Over all prime powers, the jump mass
and its first energy moment are bounded by ordinary integer sums:

    sum_{p,k} p^(-k beta)/k <= sum_{n>=2} n^(-beta),
    sum_{p,k} (log p) p^(-k beta) <= sum_{n>=2} (log n) n^(-beta).

Both comparison series converge for beta>1 by the integral test (for
the second use eventual monotonic decrease of log(x)/x^beta). Thus the
jump measure has finite mass and finite first moment. Explicit tails
when retaining n<=B, B an integer >=3, are

    R_mass(B) <= B^(1-beta)/(beta-1),
    R_energy(B) <= B^(1-beta) [log B/(beta-1)+1/(beta-1)^2].

The inequalities follow from the decreasing integrands on [B,infinity),
since beta>1 and log(3)>1. They also prove normal convergence of the
logarithmic series and its first s-derivative on every closed sub-half-
plane Re(s)>=sigma>1, by replacing beta by sigma. The log series
H(s)=sum_{p,k} p^(-ks)/k is therefore holomorphic on Re(s)>1, with
derivative obtained termwise; the Euler product gives exp(H(s))=zeta(s).
On the positive real slice H(beta)=log zeta(beta)>0. The normalized
characteristic exponent H(beta-it)-H(beta) is well-defined without
taking a principal complex logarithm, equals zero at t=0, and has
uniform truncation error <=2 R_mass(B) for real t. Its t-derivative
has uniform error <=R_energy(B). A Poisson number of jumps with rate
H(beta), and jump law obtained by dividing the jump measure by this
rate, has exactly that characteristic function; uniqueness of
characteristic functions identifies the resulting distribution with
log N for P(N=n)=n^(-beta)/zeta(beta). This is the sign-reversed form of
[Aoyama–Nakamura, Proposition 1.7](https://doi.org/10.3836/tjm/1391177986).

In particular -H'(s) has coefficient (log p) p^(-ks), the exact
`PacketPrimeTrace.laplaceTerm` at index (p,k-1). Curvy's existing
`hasSum_forward` proves the logarithmic derivative identity on this
half-plane; we do not duplicate that theorem. The argument above gives
a written analytic bridge and quantitative tails, not a new
kernel-checked theorem about holomorphic functions, real powers,
probability spaces or differentiation.

Neither the finite-sum result nor these analytic estimates exhibit
a global arithmetic-geometric space. They do not normalize a jump law
at beta<=1, where the total jump mass diverges (the increasing Euler
products for beta=1 diverge, and decreasing beta only increases the
positive summands). They do not justify extending the positivity or
probability interpretation through analytic continuation, or recovering
the zeta zeros by an operator.

## Verification receipt for the new finite recurrence

Using the unmodified Lean 4.36.0 release (commit
611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9), the standalone module compiled
with `-DwarningAsError=true`. All eight named theorems passed the topic
axiom report (only propext, Classical.choice, Quot.sound), and
`leanchecker -v Curvy.PrimeGasRecurrence` replayed the module. The
ordinary Python regression passed the original 288 cases (11,168 cells)
plus 56 recurrence cases and 320 coefficients, comparing exact
rational recurrence with independently expanded truncated polynomial
exponentials and geometric coefficients. The controls include q=0,
negative q and q>=1 as formal boundary cases, not probability laws.
Optimized Python exited 1 with the required refusal. The new module is
imported from Curvy.lean and topic audit is in scripts/audit_prime_gas.lean.
Consult the checkpoint for the distinct full-project verification status.
