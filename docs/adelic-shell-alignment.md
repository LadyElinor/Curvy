# Adelic signed nonunit-shell alignment (G3)

Date: 2026-12-18. This is a comparison of local distributional coefficients, not a construction of a global arithmetic flow.

## Existing results retained

| Existing module | Scope retained |
|---|---|
| [LocalDilation](../Curvy/LocalDilation.lean) | Ultrametric denominator, both complete shells (all unit multiples), square-root centering, fixed tubes, conditional density transfer. |
| [SpectralTests](../Curvy/SpectralTests.lean) | Existing signed packet term, inverse mass uniqueness, centered pair, injective reindex/finite cutoff, isolated even tests. |
| [PacketPrimeTrace](../Curvy/PacketPrimeTrace.lean) | Prime-power indexing and convergent forward Laplace/log-derivative identity, uniqueness of forward weights. |
| [PrimitivePacketTrace](../Curvy/PrimitivePacketTrace.lean) | Scalar time-circle contributions and finite label mean; these do not manufacture an inverse factor. |
| [TransverseHaar](../Curvy/TransverseHaar.lean), [IndependentTowerTrace](../Curvy/IndependentTowerTrace.lean) | Normalized image fractions on finite-dimensional additive grids; constructed tensor return traces and inverse marginal failure/limit. |
| [ThetaTrace](../Curvy/ThetaTrace.lean), [spectral tests](spectral-tests.md) | Algebraic block comparison and explicit-formula convention; not a geometric trace construction for the adeles. |

## Primary-source convention and normalization (written derivation)

Connes, [arXiv:math/9811068v1](https://arxiv.org/pdf/math/9811068), §VII Theorem 4, p. 31, derives a **finite set of places** cutoff trace asymptotic: a term supported at the identity, a sum over places of principal-value local integrals with integrand h(u⁻¹)/|1-u|, and a remainder tending to zero. This uses embeddings of individual local field multiplicative groups, not a product of image fractions. The global assertion in §VIII is tied to RH for the corresponding L-functions; it is not an unconditional consequence of the finite-place theorem.

Appendix II, (2), (7), (8), normalizes multiplicative Haar by asymptotic mass log Λ of the region 1≤|u|≤Λ. For Q_p^×, the value group is p^Z and the compact norm-one subgroup is Z_p^×. Every valuation shell is a translate of that subgroup and hence has the same Haar mass a. The region contains floor(log Λ/log p)+1 such shells. Its mass divided by log Λ tends to a/log p. The normalization thus forces **a=log p**, not 1, and not k log p at the k-th repetition. This is a written Haar normalization derivation, not a new Lean construction of multiplicative Haar.

Write q=p^k>1, L=log p, and t=log |u⁻¹|=-log|u|. A radial test h(u⁻¹)=g(t) makes the shell integrands constant:

| u shell | time | p-adic norm of 1-u | raw local coefficient |
|---|---:|---:|---:|
| p^k Z_p^× | +log q | 1 | L |
| p^(-k) Z_p^× | -log q | q | L/q |

To match the **prime side** of Curvy's centered explicit-formula convention, multiply the local test at each t by -exp(-t/2), equivalently -sqrt(|u|_p). Both signed coefficients are then -L/sqrt(q). The negative sign is the explicit-formula convention on the zero side after rearrangement, not a negative Haar measure or a declaration that the uncentered local trace is negative. The factor L comes from shell Haar normalization. No half-density shift is applied to a different operator without deriving its normalization.

## Checked integration bridge

[AdelicShellAlignment.lean](../Curvy/AdelicShellAlignment.lean) reuses LocalDilation.shell_factors. It formalizes the **set-integral** step missing from the pointwise factor result. Given a measure on Q_p with the two nonunit shell masses ENNReal.ofReal(log p) (as for the restriction of normalized multiplicative Haar transported into the field), it proves:
- measurable shells and constant shell integral;
- `signed_eq_twist` for a nonzero local multiplier;
- `raw_shell_pair`, `signed_shell_pair`, and `packet_integral`: the sum of the two signed integrals equals the existing SpectralTests.packetTerm at (p,k-1).

The shell mass is an explicit premise. This is a finite-shell evaluation with no assertion of an ambient trace-class operator, actual Lean construction of the normalized multiplicative measure, or regularized integral on the unit shell. The radial test may be arbitrary in the checked shell evaluation, because it restricts to a constant on each shell. To apply Connes's theorem one must separately satisfy its test-space and operator hypotheses.

For a compactly supported radial test on log time that vanishes near zero, only finitely many (p,k) with p^k≤exp(R) contribute for support in [-R,R]. In a finite set S of places, summing these local integrals and taking the signed centered convention yields the corresponding finite-prime packet sum. The support is the union of place shells, not their multiplicative convolution. Once S contains those finitely many primes the nonzero finite-place contribution stabilizes; this is a statement about the prime-side distribution acting on this test, not convergence of a sequence of global trace operators. Existing SpectralTests.reindex/finite_cutoff supply the arithmetic reindexing.

## Exact independent controls

[scripts/check_adelic_shells.py](../scripts/check_adelic_shells.py) enumerates representative units mod p^d for p=2,3,5,7,11, d=1,2,3, k=1,2,3,4, both orientations. Rational p-adic norm is computed from trial valuations on numerators/denominators. Normalize the finite unit average to one and keep log p as a symbolic primitive-length label. Sign and rational square determine each normalized centered coefficient exactly; squares are never summed as coefficients. This is an independent finite regression of the integrand and normalized shell totals, not an approximation theorem for Haar or for the trace operator.

For these selected primes up to n=120, compare the additive support with integer trial factorization. Predeclared atom checks at ±log 2, ±log 3, ±log 4, ±log 8, ±log 9 give the primitive length label and squared coefficient 1/n. ±log 6 has no atom, nor log 10, log 12, log 15. The nonzero shell set has no atom with 0<|t|<log 2 (and does not include t=0). At p=2,k=2, the raw inverse fraction is 1/4, centered coefficient per orientation -L/2; a scalar circle inverse weight L would differ by factor 4.

Compare actual finite modular image fractions for two independent prime coordinates. A product fraction 1/(p^k q^j)>0 at a mixed integer is not an admissible prime-return coefficient at log(p^k q^j) in the additive support. It would produce a spurious atom if used in a Cartesian convolution time model. A bare product image mass is not itself a trace or a time distribution. For extra independent same-prime directions, centering the product inverse fraction p^(-kr) yields a normalized squared coefficient p^(k-2kr), strictly below p^(-k) when r>1. This checks the already proved tensor no-go against the local target; it does not duplicate or alter that theorem.

## Outstanding geometric premises

The local coefficient is exactly aligned under its stated Haar and test conventions. The singular unit shell (including u=1), the principal-value prescription tied to the additive character, the identity divergence and subtraction, the archimedean term and global cutoff remainder require independent justification for the proposed geometry. A test vanishing near t=0 removes unit-shell contributions from this comparison, but says nothing about the full regularized distribution for tests through t=0. The archimedean place has not been excluded from the full trace. Connes–Consani [Geometry of the Arithmetic Site, arXiv:1502.05580](https://arxiv.org/abs/1502.05580) supplies a related geometric framework, not a theorem identifying Curvy's local tower product with the adelic global trace. No construction of a global operator or proof of RH follows.
