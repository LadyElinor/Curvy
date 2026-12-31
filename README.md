# Curvy

Curvy is a Lean exercise about a simple model of the Riemann zeta Euler product.
Give each prime $p$ a circle of length $\log p$. Its first frequency
$2\pi/\log p$ tends to zero as $p$ grows. There are infinitely many such
frequencies below every positive cutoff, while the set of zeta-zero ordinates
in the same bounded interval is finite. The mismatch follows by removing a
finite set from an infinite one.

The opposite problem occurs if we keep only finitely many primes. Every
fixed multiple of their mode count eventually falls below the number of
actual zeta zeros counted with multiplicity. Lean proves the
[Riemann–von Mangoldt estimate](docs/spectral-counting.md) and recovers
that count from the exterior complex at every height.

The harmonics $2\pi k/\log p$ are the imaginary parts of the poles of the
individual factor $(1-p^{-s})^{-1}$. The classical explicit formula gives
zero ordinates a different role. For $\rho=\beta+i\gamma$ and $u=\log x$,
the zero term in the Chebyshev function contains
$x^\rho=e^{\beta u}e^{i\gamma u}$, so $\gamma$ is an angular frequency in $u$.
[Von Mangoldt’s explicit formula](https://mathworld.wolfram.com/MangoldtSummatoryFunction.html)

The [original exercise](https://github.com/LadyElinor/Curvy/blob/213a7406d61bbf7e7caa22ab3bf8928842b76cf2/Curvy.lean)
covers the Euler product, distinct zero heights and the finite-circle count.
The additional modules test the algebraic consequences of specific trace models.

The [Frobenius circles](docs/frobenius-circles.md) keep the period $\log p$
and let a matrix act on each return. In the standard representation of $S_3$,
a transposition contributes zero at $\log p$ and $2\log p$ at $2\log p$.
The same character occurs in the packet complex and the local exterior
determinants. For finite groups the signed sums in the two exterior
regions give the [logarithmic derivatives](Curvy/Frobenius/Global.lean)
of the full products. Dirichlet characters recover their L-series.
The trivial line recovers the original global cohomological trace.

For [the cubic and the quartic twist](docs/cubic-twisted-trace.md), Lean
derives the classes at 2 and 3 from the splitting field of $x^3-4x+1$.
At 229 the inertia-fixed line contributes $1-X$ to the Euler denominator.
In a separate Dirichlet example of conductor 5, the cohomological trace
equals a finite contour expression with both packet sums and all boundary terms.

The [one-sided prime-window theorem](docs/prime-window.md) gives a route
back from prime powers to zeros. Lean proves that a zero with real part
greater than $\theta>0$ forces a smoothed prime remainder to exceed
$y^\theta$ somewhere in every sufficiently late $[Y,Y^{3/2}]$.
Consequently a suitable upper bound on arbitrarily late windows for
every $\theta=1/2+\varepsilon$ implies RH. The
[arithmetic premise](Curvy/PrimeWindow/Criterion.lean) remains open here.

Each proposed window admits a [finite test](Curvy/PrimeWindow/Grid.lean)
using factorials and least common multiples. A further
[reduction to integer blocks](docs/layer-blocks.md) uses primes alone.
Removing higher powers costs $(2+o(1))n^2$ in the logarithm of the first
$n$ layers of $(n^3)!$. Prime squares account for the leading term.
The prime deficit is $o(n^3)$ unconditionally. The required one-sided
$n^{2+\varepsilon}$ bound on arbitrarily late blocks remains open.

The same integral return
map detects [repeated factors](Curvy/PrimeWindow/Companion.lean) in a
primitive sum. Powering a companion preserves the original height
inequality with the same constant. The bounds needed for abc and RH
remain open here.

[Exact prime orders](docs/prime-orders.md) separate two effects of repeated
traversals. Resolution four detects every prime of order exactly three.
Later traversals can still add cost. Lean proves that exact addition
alone allows unbounded height even when this selected product is one.
For primitive sums of 3-full integers the [height calculation](Curvy/PrimeOrders/Total.lean)
has explicit spectral hypotheses. Curvy proves a separate elementary
bound when the selected product is sufficiently large.

On the [degree-twelve cover](docs/local-x.md), Lean counts the six
positive contacts over the algebraic closure of $\mathbb Q_p$ for
$p\ge5$. Optimizing the ordinary test with derivative floor $m-1$
gives a gain between $0.123634815\log p$ and $0.123634817\log p$
from order four to five.

The [two lifts](docs/period-lifts.md) now come from the first-order
quotient of Fontaine’s Witt ring. At contact order $m$ the measured
isolated exponent is exactly $\min(z,e,2m-z)$, where $e=m$ if $p\mid m$
and $e=m-1$ otherwise. Lean also proves two bounds for readings that
share a column across frequencies. Applying them at the remaining
arithmetic marks and proving the global upper estimate are open here.

The [integer reading test](docs/integer-jets.md) asks for one integer at each
site matching the balanced first-order readings at every prime. Exact
addition picks a single determinant class modulo $abc$. A common shift
can attain all the local maxima on the original prime supports. For each
positive integer $L$, more than $L$ integers $0<n<9216L$ give a sum
$1+n=n+1$ on which every compatible pair has absolute gap greater than
$(n+1)/1000$. This rules out
uniformly small gaps in that model. One additional digit per prime in
the mixed return determinant detects the restriction.

The [completion roadmap](ROADMAP.md) separates the first release checklist
from the open research questions. A [two-variable determinant](docs/joint-determinant.md)
now recovers both local spectral factors on its axes. Its mixed coefficient
tests additive compatibility. [Resolution and support](docs/resolution.md)
explain how to recover the arithmetic depths from a supplied integer.
The [six-label calculation](docs/six-label-gap.md) shows how much
compatibility can cost even when all the labels differ and the levels
can vary independently.

A [shared-coordinate test](docs/shared-label.md) detects when two sums
pass separately but cannot use the same companion. For $1+8=9$ and
$8+19=27$ with outer coordinates $1,113$, separate middle values
$20,40$ work. No common value works. The trace on the shared basis
vanishes. Changing 113 to 109 admits the common value 44.

The [four-face construction](docs/four-faces.md) makes one return at
each prime act on all four residues. Its determinant gives one Euler
factor in each direction. Its mixed coefficient tests all four sums.
At fixed endpoints $1,109$, both $9$ and $44$ are positive primitive
middle candidates with the same spectral data. Only $44$ passes.
Lean proves that the two axes, exterior sections and all signed returns
can decide the test on positive primitive candidates exactly when every
label is squarefree. Then the test accepts every such candidate.
[Shifting the second mark](Curvy/ReturnClasses/Shifts.lean) recovers
the relative residues and preserves them under normalized refinement.

The [specialization test](#arithmetic-specialization-at-2) found extra
invariant classes at 2. The [higher cohomology calculation](#higher-cohomology-and-supports)
shows how the finite cancellations depend on cutoffs and supports. The
[primitive packet trace](#primitive-packet-trace) gives a normalized
orbitwise trace and recovers the forward logarithmic derivative of zeta.

The [spectral roadmap](docs/spectral-roadmap.md) sets out the explicit formula,
comparison tests and conditions for a spectral realization.
[Signed returns and the real place](docs/spectral-tests.md) covers the four
verified prime windows, both pole residues and unconditional real-place
convergence. [JensenCount](Curvy/JensenCount.lean) proves a two-sided
$O(T\log T)$ upper bound with multiplicities. For smooth compact tests
the zero sum converges absolutely with truncation error $O_g(\log R/R^2)$.

The manuscript [Finite windows and graded traces for the Guinand–Weil explicit formula in Lean 4](papers/guinand-weil/)
includes the proof, a comparison with prior formalizations and a declaration guide.
[GuinandWeilWindows](Curvy/GuinandWeilWindows.lean) bounds the corrected finite zero sum
in four support windows for every real height $R\ge 1$.

[GuinandWeil](Curvy/GuinandWeil.lean) proves the classical explicit formula
for real even smooth compactly supported tests. The [contour proof](docs/contour-comparison.md)
identifies the multiplicity-weighted zero sum with the prime, real-place and
pole terms.

The [theta quotient and local transfers](docs/theta-trace.md) extend the
comparison to every real smooth compact test. [GeometryTrace](Curvy/GeometryTrace.lean)
equates the associated graded trace of a lattice model with finite residue
traces, a Gaussian phase integral and two boundary terms. Reverse transfers
use dual refinement maps.

The [exterior complex](docs/exterior-complex.md) takes the two local
determinant products and a Gaussian as input. Entire continuation forces
the two input moments to vanish. [ExteriorCohomology](Curvy/ExteriorCohomology.lean)
computes $H^0=0$ and $H^1$ equal up to isomorphism to the theta quotient.
[ExteriorTrace](Curvy/ExteriorTrace.lean) recovers the signed returns and
the boundary trace. A [counterexample](Curvy/ExteriorControl.lean) shows
why the finite factors and central phase alone leave the spectrum
underdetermined. [RealGluing](Curvy/RealGluing.lean) adds a local symmetry.
For a differentiable profile with $f(0)=1$, assume the product
$f(x)f(y)$ is rotation invariant. Every positive Gaussian width works
on the right alone. A single entire pair with nonzero output satisfying
both exterior equations exists exactly when $f(x)=e^{-\pi x^2}$.
Fourier self-duality then follows.

The [RH interface and spectral energy](docs/rh-bridge.md) prove that classical
RH is equivalent to preservation of every finite-window energy. A separating
family of positive forms with the centered adjoint identity on the full
quotient requires, and follows from, RH together with simplicity of the
nontrivial zeros. These are equivalences. Curvy assumes neither statement
as an axiom.

[Finite returns and spectral bounds](docs/return-rigidity.md) gives a
sample count for comparing two finite traces. For the normalized inverse
tower matrices, a matching finite expansion must have net weight one at
$2^{-r}$ for $r$ independent coordinates. Unit weights give multiplicity
one there. The [height-window criterion](Curvy/WindowTrace.lean) proves
that RH is equivalent to boundedness of the **sum** of graded traces in
each fixed height window over all positive integer times. An independent
proof of those bounds remains open in this project.

[Return growth and Möbius cancellation](docs/return-growth.md) gives the
exact exponential rate in every nonempty window. It also reduces RH to
one sequence of finite real sums $A_m$ computed without a list of zeros.
Lean proves
$\limsup |A_m|^{1/m}\le\sqrt{1.07}$ unconditionally. Moving absolute
values inside the same sum gives root limsup **two**. The remaining
estimate is $\limsup |A_m|^{1/m}\le 1$.

[Arithmetic relations and spectral positivity](docs/arithmetic-relations.md)
follows the symbol of 3 and 5 through the dyadic quotients. It has order
four in the inverse limit, yet doubling both phase digits kills the
symbol assigned to them. For the primes 5 and 41, the third primes
61 and 241 give identical pairwise quadratic signs and different
splitting of the last square root.

On $\mathbb Z_p^r$, Haar mass forces the energy-preserving forward
amplitude $p^{mr/2}$. In rank one the adjoint acts by the existing
transfer matrices on residue observables. On the graded zero spectrum
the energy of the all-ones vector after one step is **at least** its
initial energy on every whole height window. Proving the reverse
inequality would prove RH. This test is equivalent to positivity of
the trace matrices built from integer time differences.

[Exact sums and primitive companions](docs/companions.md) tests how much
information prime-orbit lengths retain about addition. For coprime
$a+b=c$ and $D=\operatorname{rad}(abc)$, infinitely many primitive
companions with distinct slopes attain the same minimum gap $c/D$.
Controlling their normalized second coordinates with linear growth in
the index is equivalent to the abc bound at the same exponent.
The calculation supplies no independent bound on $c/D$.

[Sharing a companion across four sums](docs/companion-gluing.md) tests
both ways of adding three inputs. Two balance equations and common
determinant parity characterize simultaneous primitive minima. If the
outer levels can adjust, one congruence and a parity check decide
feasibility. For the inputs $(1,31,3)$, letting the inner multipliers
differ lowers the optimal end-to-end gap from $98/3$ to $2/3$.
Run `python3 scripts/companion_search.py 1 31 3` to see both witnesses.

[Additive classes and mixed return traces](docs/return-classes.md) uses
the same finite matrices for a second test. The ordinary tensor trace
determines $D=\operatorname{rad}(abc)$ at the specified depths. Pairing
the return with its transpose gives $abc/D$. With two input translations
the pairing tests companion reuse, including across four relations.
The separate exterior determinants forget these translations.

[JointDeterminant](Curvy/ReturnClasses/JointDeterminant.lean) keeps the
relative translation in $[XY]\det(I-XR_u-YR_v^{\mathsf T})$. Extracting
the local values before multiplication gives the exact score for a
fixed triple once the precision and prime set are sufficient. At
$1+8=9$ the marks $(8,20)$ and $(8,9)$ give 12 and 0 at every precision
$k\ge3$. [Simultaneous evaluation](Curvy/ReturnClasses/JointDepthZero.lean)
of the unmodified depth-zero factors gives a product converging to zero
throughout the open strip. The existing exterior products use separate
half-planes.

For $(1,2^n-1,1)$ with $n\ge1$, every positive compatible assignment
forces $z-x\ge2^{n-1}$ even at independent levels. Equal labels here
occupy different positions.

Even with **six distinct labels**, the [least primitive gap](Curvy/Companions/MinimumGap.lean)
$g=\min(z/d-x/a)$ can exceed any constant times the fourth root of the
diagram radical $\Delta$. For $(a,b,d)=(t^2,1,2t)$ with $t$ a power of
two at least four, [the total square](docs/six-label-gap.md) forces
$g\ge(t+2)/4$. Extra factors of three in $t+1$ make $g/\Delta^{1/4}$
unbounded along a subsequence. The [mixed determinant test](Curvy/ReturnClasses/DetectedGaps.lean)
detects the same minimum at every sufficiently high precision for each
diagram. The obstruction concerns four simultaneous sums. A single sum
has no such shared assignment requirement.

## Lean theorems

Import [Curvy](Curvy.lean) for all declarations below. Each theorem is in the `Curvy` namespace.

| Declaration | What Lean checks |
| --- | --- |
| `orbit_euler_product` | For `Re(s) > 1`, the product of the factors `(1 − exp(−s log p))⁻¹`, one per prime, converges to mathlib’s `riemannZeta s`. |
| `firstFrequenciesBelow_infinite` | The set of distinct real numbers `2π / log p` in `(0,T)` is infinite for every `T > 0`. |
| `zetaHeightsUpTo_finite` | Actual zeros in the open critical strip have finitely many distinct imaginary parts in `(0,T]`. The proof uses compactness of the enclosing rectangle. |
| `independent_circles_mismatch` | Infinitely many first frequencies in `(0,T)` remain after removing all those zeta-zero heights. |
| `harmonic_le_iff`, `finiteModeCount_le` | On a fixed finite set of circles, counting positive integer harmonics through height `T ≥ 0` gives at most `(T / (2π)) · Σ log p` modes, counted per circle. |
| `finite_circles_below_smooth` | Every fixed nonnegative multiple of this finite mode count is eventually smaller than the smooth Riemann–von Mangoldt term `u(log u − 1) + 7/8`, where `u = T/(2π)`. |
| `finite_circles_below_count`, `finite_circles_below_spectrum` | The same strict comparison holds against the inclusive zeta count and against the algebraic spectral count at every choice of residue levels. |
| [RiemannVonMangoldt](Curvy/RiemannVonMangoldt.lean) · `Counting.inclusive_estimate`, `riemann_von_mangoldt`, `zero_count_limits` | The error from the smooth term is at most `Counting.rate` times $\log T$ for every $T\ge4$. Both the $T\log T$ and $T$ coefficients follow. |
| [SpectralCounting](Curvy/SpectralCounting.lean) · `Descent.spectralCount_eq` | Summing the filtration lengths at positive-height nonunits of the exterior quotient through $T$ gives `zetaZeroCount T` exactly. |
| [Shared](Curvy/ReturnClasses/Shared.lean) · `ReturnClasses.Shared.trace_eq`, `common_label` | The product trace on a shared residue basis detects a common lift and counts its kernel multiplicity at every sufficient pair of precisions. |
| [SharedCRT](Curvy/ReturnClasses/SharedCRT.lean) · `ReturnClasses.Shared.quotient`, `trace_crt` | With invertible endpoint coefficients, the obstruction group is cyclic of order $\gcd(m,n)$ and a single congruence determines the trace. |
| [PrimeBlock](Curvy/ReturnClasses/PrimeBlock.lean) · `ReturnClasses.PrimeBlock.power_trace`, `x_axis`, `y_axis`, `recover` | On a product of residue spaces each positive iterate has trace one, and the normalized mixed coefficient recovers every incidence. |
| [BlockExterior](Curvy/ReturnClasses/BlockExterior.lean) · `ReturnClasses.Marked.simultaneous`, `quotient`, `trace` | Independent prime and precision refinements recover the two exterior products and stabilize the mixed test. The exterior quotient and signed trace agree with the earlier calculation. |
| [Endpoints](Curvy/ReturnClasses/Endpoints.lean) · `ReturnClasses.Four.eliminate`, `trace_passes` | Two divisibilities and two gcd conditions decide if a common middle residue exists on all four faces. |
| [PrimitiveTrace](Curvy/ReturnClasses/PrimitiveTrace.lean) · `ReturnClasses.Four.profile_iff`, `spans_eq`, `bounded` | Filtering actual integer lifts recovers the common parity condition, all allowed gaps and the exact bounded optimization. |
| [SpectralLoss](Curvy/ReturnClasses/SpectralLoss.lean) · `ReturnClasses.Four.decodes_iff`, `collision` | For each resolved diagram with a nonsquarefree label, two positive primitive candidates agree on the specified spectral observations and disagree on the arithmetic test. |
| [RealGluing](Curvy/RealGluing.lean) · `RealStationary.glues_iff`, `RealStationary.consequences` | Normalized differentiable profiles with rotation-invariant products and nonzero common output yield the Gaussian and exclude the twist with an extra spectral point at 2. |
| `exists_harmonic_in_window`, `harmonicFrequencies_infinite_in_window`, `harmonic_window_mismatch` | Every open interval (a,b) with 0 ≤ a < b contains infinitely many distinct positive harmonics absent from the set of zeta heights. |
| `prime_period_multiples_ne` | Distinct prime periods have no common positive integer multiple. |
| [ArithmeticWindows](Curvy/ArithmeticWindows.lean) · `log_lcmUpto_ratio`, `centeredPrimeWeight_two`, `centeredPrimeWeight_four`, `centeredPrimeWeight_six` | Each log increment of lcm(1,…,n) is the von Mangoldt weight at that step. The centered coefficients at 2, 4 and 6 are −√2 log 2, −log 2 and 0. |
| `centeredPrimeWeight_prime_pow`, `centeredPrimeWeight_prime`, `centeredPrimeWeight_prime_sq` | At every positive prime power the centered weight is −2 log p / √(pᵐ). The first two values are −2 log p / √p and −2 log p / p. |
| [LocalDilation](Curvy/LocalDilation.lean) · `shell_factors`, `prime_power_returns`, `prime_weight_eq_dilation` | On the entire p-adic valuation shells represented by pᵐ and p⁻ᵐ the reciprocal fixed-point denominators are 1 and p⁻ᵐ. The centered dilation factor equals 1/√(pᵐ) in both directions. Multiplying by −2 log p recovers the arithmetic coefficient. |
| [PacketAveraging](Curvy/PacketAveraging.lean) · `average_idempotent`, `trace_average`, `trace_complement`, `mean_refines` | The projection onto the common mode of N labels has trace 1. Its complement has trace N−1. Refinement into equal-size fibers preserves the average of every observable from the coarser quotient. |
| [TwoLabelComplex](Curvy/TwoLabelComplex.lean) · `differential_on_modes`, `return_commutes_iff`, `supertrace_pow`, `untwisted_returns`, `reverse_mismatch` | In the two-term complex imposing equality on two labels, the difference line maps isomorphically onto degree one. The supertrace of the m-th return is the common multiplier to power m. The untwisted value is 1. A scalar twist matching the first centered forward weight fails the first backward test. |
| [Scattering](Curvy/Scattering.lean) · `scattering_atom_obstruction` | For a complex return amplitude a with squared norm ≤ 1, 2 Re(a) = −√2 implies 2 Re(a²) ≠ −1. |
| [DyadicResidues](Curvy/DyadicResidues.lean) | Pullback by doubling fixes the common mode on two residues and sends the difference mode to the common mode. Every positive iterate fixes exactly one residue modulo every power of two. |
| [DyadicCylinder](Curvy/DyadicCylinder.lean) · `displacement_tube_mass` | Normalized additive Haar measure gives the exact mass of each displacement tube at every finite resolution. |
| [LocalDilation](Curvy/LocalDilation.lean) · `fixedTube_prime_power`, `tubeRatio_of_density` | A forward multiplier leaves the test ball at depth N, and the inverse moves it to depth N+m. The dyadic ratio also follows for arbitrary tube masses with a finite nonzero limiting density. |
| [CompactPrimeTests](Curvy/CompactPrimeTests.lean) · `compact_primeTestSum_stabilizes`, `hasSum_primeTest_window` | The centered prime sum for a compactly supported test stabilizes at a finite cutoff. Four interval tests isolate 2, isolate 4, give zero at 6, and give zero below log 2. |
| [ZeroMultiplicity](Curvy/ZeroMultiplicity.lean) · `zetaZeroCount`, `double_simple_same_height` | The sum of analytic orders over actual strip zeros through T is finite and monotone, and bounds the distinct-height count. A cubic with two distinct roots at one ordinate counts three at the upper boundary. |
| [DensityComparison](Curvy/DensityComparison.lean) · `linear_count_lt_log_count` | If N(T)/(T log T) tends to a positive constant, N eventually exceeds the absolute value of every O(T) model. The zeta specialization uses the limit proved in `zero_count_limits`. |

The model takes `2πk / log p` as the frequency of harmonic `k` on a unit-speed
circle. The proofs concern this explicit formula. The zeta-height comparison
uses distinct ordinates and allows zeros anywhere in the open critical strip.
The finite-circle comparison counts analytic orders, including the full
order at the endpoint. The $O(\log T)$ error absorbs any fixed constant,
so this precision cannot single out $7/8$. Identifying a differential
operator or a genus for the proposed arithmetic curve remains open.

## A coupled-loop test

Take two directed loops of lengths L = log 2 and M = log 3 with a fixed unitary vertex matrix U.
Write a = U₁₁, b = U₁₂ and c = U₂₁. In the ordinary trace paired against even real tests,
the orbit coefficients at L, 2L and L+M are 2L Re(a), 2L Re(a²) and 2(L+M) Re(bc).
They follow from the linear and quadratic terms of −log det(I − U diag(x,y)).
The determinant expansion is the analytic input. Lean checks the resulting algebraic contradiction. Matching both weights requires |a|² = 3/2, while unitarity gives |a|² ≤ 1.
The prime-side arithmetic identities are independent of the choice of graph.

## A prime orbit and its first repetition

In the adelic local trace, multiplicative Haar measure gives each valuation shell
mass log p. The unitary normalization of dilation and its fixed-point denominator
give the factor √|u|ₚ / |1−u|ₚ. The resulting centered geometric mass is log p / √p
at each of ±log p and log p / p at each of ±2 log p. An even test combines the two
orientations, and the prime terms enter with a minus sign when solving for the zero sum.
The Lean results above verify the calculation on the complete p-adic field and the arithmetic
equality. Connes supplies the analytic trace and its Haar normalization.
[Connes, §V, Theorem 3](https://arxiv.org/pdf/math/9811068#page=22)

Deninger identifies a packet of circles of period log p, and Morishita maps admissible
members onto the adelic prime circle with time reversed. Using Haar probability
on the profinite orbit labels, the measured packet pushes forward to one
circle with its original arclength. At p = 2, reduction modulo 7 gives two
label classes. The ordinary label trace counts both, while averaging retains
one common mode. The dyadic cyclotomic coordinate below supplies one transverse return. The
intrinsic arithmetic trace still requires control of the fibers of that coordinate.
[Deninger, Theorem 6.1](https://arxiv.org/pdf/1807.06400#page=39) · [Morishita, Theorem 3.6](https://arxiv.org/html/2508.15971v5#S3)

### Frobenius on the packet

For an included prime write $A_p=\rho(g_p)$ and $m=k+1$. The normalized
packet coefficient is $\operatorname{tr}(A_p^m)$. Reverse time uses
$\rho^\vee(g_p)=\rho(g_p^{-1})^{\mathsf T}$. The
[label calculation](Curvy/Frobenius/Labels.lean) tensors the two-label
differential below with the identity. Its alternating trace agrees with
the normalized finite average when the common multiplier is one. The
[induced action](Curvy/Frobenius/LabelCohomology.lean) on the kernel
has this same trace at every power. For the cubic field these
[cohomological traces](Curvy/Cubic/Cohomology.lean) include the
one-dimensional fibre at 229. The
[exterior calculation](Curvy/Frobenius/Exterior.lean) proves this same
coefficient multiplies the original return at every depth. See the
[proof guide and scope](docs/frobenius-circles.md) and [stage 8](ROADMAP.md#8-frobenius-on-prime-circles).

### The two-label coefficient complex at 2

On the quotient circle, take degree-zero sections (x,y) on the two labels and
degree-one sections on the sign line. The differential is x−y. The label swap
changes the sign of that line, while return at log 2 fixes both labels.
With unit coefficients the common mode contributes log 2 on each of the first
two returns. The difference mode cancels between degrees at each return.
Put L = log 2. Applying the external shift exp(−t/2) gives L/√2 and L/2
at +L and +2L. The same shift gives √2 L and 2L at −L and −2L.
To obtain the symmetric centered weights, the raw backward masses would
have to be L/2 and L/4. The Lean matrix calculation verifies cancellation in this chosen label
complex. A separate coordinate of the lifted flow explains the inverse factors.

### The dyadic coordinate of the arithmetic return

Restrict the multiplicative character of a lifted arithmetic point to the
roots of unity of 2-power order, after reduction in its residue field.
With compatible roots this gives a 2-adic exponent. Deninger’s localization
extends it to a continuous coordinate $r_2$ with values in $\mathbb Q_2$.
On the admissible locus its zero set lies precisely over 2. In the suspension,
positive time $L=\log 2$ acts by $F_2$ on the transversal, so $r_2(F_2 P)=2r_2(P)$.
A Galois change of lift multiplies the coordinate by a unit and preserves its balls.
[Deninger, §§6–7, equations (56)–(66)](https://arxiv.org/html/1807.06400v4#S7)

At level $N$ test the displacement of $y$ under $y\mapsto uy$ modulo $2^N$,
using additive Haar measure with $\mu(\mathbb Z_2)=1$. For $m>0$ and a dyadic
unit $e$, the test gives these exact values at **every** resolution.

| Time | Multiplier $u$ | Displacement tube in $\mathbb Z_2$ | Raw mass $L\,2^N\mu(\mathrm{tube})$ | On positive Haar half-densities |
| --- | --- | --- | --- | --- |
| $+mL$ | $2^m e$ | $2^N\mathbb Z_2$ | $L$ | $L/\sqrt{2^m}$ |
| $-mL$ | $2^{-m}e$ | $2^{N+m}\mathbb Z_2$ | $L/2^m$ | $L/\sqrt{2^m}$ |

Indeed $1-2^m e$ is a unit, whereas $1-2^{-m}e=2^{-m}(2^m-e)$ has norm
$2^m$. The positive half-density pullback multiplies a function by
$|u|_2^{1/2}$, as follows from Haar change of variables. This derives
$L/\sqrt 2$ and $L/2$ on the projected coordinate. In particular the
factor $L$ is the primitive length at both returns.

The two residue classes modulo 2 differ from the two **orbit labels** modulo
7. Doubling on residues takes both to zero. Its pullback sends $(x,y)$ to
$(x,x)$, has trace one, and is idempotent. At every level the only fixed
residue of $2^m$ is zero because $2^m-1$ is odd. These finite traces count the
positive return on the coordinate. The inverse acts on the localized field.

**Open proof obligation.** Construct coefficients and a localized alternating
trace for the full arithmetic packet. Prove descent under Galois and compute
the contribution of the directions forgotten by $r_2$. Every neighborhood
of a dyadic lift contains finite-kernel generic characters. Twisting one by
$x\mapsto\exp(t v_3(x))$, with $v_3(3)=1$, preserves its root-of-unity values
and changes its value on 3. Each algebraic number with nonzero valuation
excludes at most one real $t$ to avoid introducing a kernel element.
Arbitrarily small twists therefore still have finite kernel. This detects
distinct points in the same fiber and leaves their alternating trace open.
There is a sharper test in the finite-kernel class. If successive positive
returns of a generic character converged to a dyadic point, evaluation at
3 would imply $\chi(3)^{2^n}\to 1$. A complex number with this property
is a root of unity of 2-power order. For large $n$ its small arguments
double without wrapping, so convergence forces them to be zero. This puts
an infinite-order power of 3 in the kernel. Hence a contracting disk on the
coordinate cannot lift equivariantly in this class.
The Lean modules verify the coordinate algebra and Haar calculation. The
construction of the coordinate and this fiber argument are given in prose.
[Deninger, §9, Theorem 9.2 and its proof](https://arxiv.org/html/1807.06400v4#S9)

### What evaluation at 3 contributes

A complex logarithm of the value at 3 has ordinary de Rham local index one at
every signed return. Keeping the compatible square roots of 3 adds a dyadic
phase digit. At cyclotomic depth n, the Galois action on the observed digit
leaves exactly 2ⁿ classes. A return of m periods reaches a fraction 2⁻ᵐ of
the classes at depth n+m. Arbitrarily many such classes can be distinguished
near a dyadic packet point even with every rational evaluation and every
root-of-unity value held fixed.

With additive Haar measure on both observed dyadic coordinates, the radical
digit gives an extra raw factor 1 forward and 2⁻ᵐ backward. Full Galois
descent on these observations preserves this result. The remaining issue is
to derive the relative coefficients and measure for the arithmetic packet.
For the admissible classes considered here, every nonempty open set in the
suspension has an unbounded continuous observable. Consequently every
compactly supported continuous scalar function on it vanishes everywhere. Compact support in flow time
is a separate condition. The [derivations and proof obligations](docs/relative-trace-at-two.md)
give the character constructions, the compactness argument, and a case where
the relative coefficient on a compact family of disks can be calculated.

| Lean module | Verification |
| --- | --- |
| [RadicalAverage](Curvy/RadicalAverage.lean) | Exact cyclic averages, their moments, and invariance under a change of representative or uniform repetition. |
| [RealReturn](Curvy/RealReturn.lean) | Exact Lebesgue displacement mass on the real log-modulus line and its half-density factors at both signs. |
| [RelativeComplex](Curvy/RelativeComplex.lean) | Pullback commutes with the polynomial derivative. The line and plane indices, two-lift average and finite product of plane indices follow from the graded traces. |
| [KummerClasses](Curvy/KummerClasses.lean) | Classification of translations by the multiples of a p-adic integer, residue count and exact image fraction of the return between levels. |
| [KummerReturn](Curvy/KummerReturn.lean) | The joint displacement determinant and its signed factors under a unit twist and a shear. |
| [PinchedObservations](Curvy/PinchedObservations.lean) | Equivariant ordinary deformation on the projected model. A missing limit in every neighborhood excludes compact neighborhoods and nonzero compactly supported cutoffs there. |

### Coefficients on the tower of square roots of 3

At depth n, a branch observable is a function on ℤ/2ⁿℤ. Pullback repeats
each value on its two lifts. Normalized transfer averages the two values and
recovers every pulled-back observable. The incoming return divides the digit
by 2ᵐ on its image and extends by zero outside it. This raises the required
depth by m. Averaging back to depth n gives a matrix with trace 2⁻ᵐ,
while the forward matrix has trace one. At +L, +2L, −L and −2L the relative
factors are **1, 1, 1/2 and 1/4** at every depth and in the limit. A test that
only records whether a cell meets the fixed-point tube has no unrestricted
joint limit as root depth and spatial resolution both grow.

Two arithmetic tests delimit this result. The finite-level branch functions
give genuine Galois-invariant germs on the original arithmetic transversal.
Infinitely many independent germs restrict to zero on the central fiber.
In the integral quadratic ring the divided trace already fails to descend
to the reduced characteristic-two point at the first root. Identifying the
relative complex of the full packet remains open. The [construction, proof
and comparison of the four returns](docs/root-tower-coefficients.md) is
independent of the original circle-frequency comparison.

| Lean module | Verification |
| --- | --- |
| [RootTowerCoefficients](Curvy/RootTowerCoefficients.lean) | The bonding maps, split into coarse and mean-zero observables, and compatibility with the forward return. |
| [RootTowerTrace](Curvy/RootTowerTrace.lean) | The partial inverse, its finite averages, the signed traces at every depth, and their limit. |
| [RootTowerOrbitTrace](Curvy/RootTowerOrbitTrace.lean) | Trace on a finite orbit quotient and the effect of positive orbit weights on the adjoint trace. |
| [RootTowerLimit](Curvy/RootTowerLimit.lean) | Averaged and set-valued tests for two independent cutoffs, including the failure of an unrestricted joint limit for the set-valued test. |
| [RootTowerShells](Curvy/RootTowerShells.lean) | Independent locally constant shell indicators and their forward shift. |
| [RamifiedRoot](Curvy/RamifiedRoot.lean) | The regular trace in a free quadratic algebra, its integral divided trace and its obstruction on the reduced dyadic fiber. |

### Independent radical towers at distinct odd primes

For any finite family of `r` distinct odd primes, integer valuations at those
primes prove Kummer independence over ℚ(μ₂∞). The resulting Galois group of
the cyclotomic/radical field over ℚ is ℤ₂ʳ ⋊ ℤ₂×. Character precomposition
acts on the observed digits by `(b,k) ↦ (e b,k+b c)`. These arithmetic field
identifications are written proofs; Lean checks the valuation criterion and
the action algebra with their hypotheses explicit.

At nonzero cyclotomic depth `j`, the descended phase count is `2^(r*j)`.
After `m` returns the image occupies fraction `2^(-r*m)` of the finer phase
classes. For the roots of 3 and 5 at depth two, 16 classes occupy 16 of 64
classes after one return and 16 of 256 after two. Tensoring the existing
coefficient maps gives relative factors **1, 1, 2⁻ʳ, 2⁻²ʳ** at +L, +2L, −L
and −2L. These finite traces are stable in root depth and survive finite
Galois descent with pushed Haar measure.

Increasing the number of coordinates reveals a separate obstruction:
adding and then uniformly forgetting one tower multiplies the backward
operator by 2⁻ᵐ. With countably many coordinates, the dilation image has
product Haar measure zero, so pullback cannot act on Haar L² equivalence
classes. This obstructs an observation-independent use of this coefficient
model. It proves no failure of the full arithmetic trace or of RH.
Counting transfer and a central coefficient quotient offer different
operators with unit finite traces; both require an arithmetic comparison.
The [proof and coefficient analysis](docs/independent-radical-towers.md)
separates these possibilities and states their limitations.

| Lean module | Verification |
| --- | --- |
| [IndependentKummerAlgebra](Curvy/IndependentKummerAlgebra.lean) | Valuation detection of exponent relations, the joint right action, and commutation with dilation. |
| [IndependentPhaseCounts](Curvy/IndependentPhaseCounts.lean) | Vector translation classes, phase counts, return injection and occupied fractions for every finite number of coordinates. |
| [IndependentTowerTrace](Curvy/IndependentTowerTrace.lean) | Tensor coefficient maps, signed traces, coordinate-forgetting defect, and decay of finite traces with coordinate count. |
| [IndependentTowerDescent](Curvy/IndependentTowerDescent.lean) | Arbitrary finite equivariant quotient with pushed orbit weights, and the relative cyclotomic normalization. |

See the [verification receipt](docs/independent-towers-verification.md) for
the pinned build, individual kernel replays, and axiom audit. Exact finite
controls run with `python3 scripts/check_independent_towers.py`.

## Arithmetic specialization at 2

The [specialization argument](docs/arithmetic-specialization.md) compares
ordinary locally constant rational germs along the same dyadic fiber using
two choices of base. Invariance under odd powers is an additional condition.

| Which data must be close to their central values? | What survives? |
| --- | --- |
| Only the dyadic radius | The germs fixed by all positive odd powers form one constant line. |
| Dyadic radius and the character value at 3 | Infinitely many independent germs vanish on the central fiber while remaining fixed by every positive integer power. |

The difference is visible in the cube roots of 3. If the character kills
exactly the 3-primary roots of unity of order dividing `3^h`, observe its
value on the `3^h`-th root of 3 relative to the principal branch. Cubing
moves the observation one level deeper. The order of this phase survives
every power map. On the central fiber the phase is always one.

The restricted square-root system has its own exact calculation. Quotienting
by functions killed by a forward power leaves a reversible shift when root
depths vary without a common bound. The shift has no periodic classes.
In this system the difference between cubing and identity has a one-dimensional
kernel and zero cokernel. Its surviving line contributes one at every signed
dyadic return. With the local-field factor this gives log 2 / √(2ᵐ) per
orientation at all positive repetitions. The enriched arithmetic example
above shows why the coefficient comparison is essential.

The character-space arguments are written proofs. Lean verifies the
coefficient algebra, the finite-prime reduction and the phase obstruction
with explicit hypotheses. The [counting proof](docs/spectral-counting.md)
supplies the logarithmic error bound away from zero heights and extends
it through every endpoint. Constructing a global complex from these
character spaces remains open.

See the [verification record](docs/specialization-verification.md) for
the nine specialization modules, 71 audited theorems and finite checks.

## Higher cohomology and supports

Does each extra cube-root class acquire a single cancelling class in
degree one? For the [odd-power complex](docs/higher-cohomology-and-support.md),
a prime q other than 2 or 3 detects the sector of order 3ᵃ exactly when
the multiplicative order of 3 modulo q has 3-adic valuation a.

| Generators | Degree 0 | Degree 1 | Higher degrees | Signed trace |
| --- | ---: | ---: | ---: | ---: |
| 3 | 1 | 0 | 0 | 1 |
| 3, 7 | 1 | 1 | 0 | 0 |
| 3, 7, 13 | 1 | 2 | 0 | −1 |

These are the images of the order-three **scalar** cochains in cohomology.
With all odd primes every noncentral sector has infinitely many independent
degree-one witnesses. When both the phase cutoff and the finite prime
set grow, [arbitrary_exhaustion](Curvy/SectorCutoffs.lean) proves that
the sums can realize **any integer sequence**, even with nested sets
eventually including every prime. This allows choosing extra primes
early. No canonical regularization or full trace follows.

Extension by zero retains these sectors. Proper support removes them
and all degree-zero sections. Using every neighborhood of the central
fiber removes them and retains the constant line under ordinary odd
invariance, but the derived invariants have additional degree-one
classes even there. The [proof and verification record](docs/cohomology-verification.md)
distinguishes the geometric arguments from the 33 Lean results.

## Primitive packet trace

On the primitive character presentation at a prime p, normalize the
invariant measure on the orbit labels to have mass one. Translating in
time on the circles and averaging their scalar traces puts mass log p
at every signed integer multiple of log p. The result is independent of
finite label resolution. On positive times the Laplace sum is exactly
−ζ′(s)/ζ(s) for Re(s)>1. Even if each prime and repetition receives its
own complex multiplier, agreement on a real tail forces all multipliers
to equal one. [Packet trace and support comparison](docs/primitive-packet-trace.md)
· [Lean forward identity and converse](Curvy/PacketPrimeTrace.lean)

On the actual dyadic packet, the suspension subspace topology has only
two open sets. Its ordinary sheaf cohomology gives trace one at every
time, including between the orbit returns. The height increment under
cubing prevents an odd-power-invariant normalized extension to all
admissible locally constant coefficients. These facts locate the extra
structure used by the orbitwise trace. [Verification record](docs/packet-trace-verification.md)

## Reproduce

Use [elan](https://lean-lang.org/install/), the checked-in toolchain and
Lake manifest, and Python 3.8 or later. From the repository root, fetch the Mathlib
cache and run the local verification suite.

```sh
lake exe cache get
python3 scripts/verify.py
```

[verify.py](scripts/verify.py) stops at the first failure. It runs the
arithmetic geometry, cohomology, companion, [four-face](scripts/check_four_faces.py),
[Frobenius](scripts/check_frobenius.py), [cubic and quartic](scripts/check_cubic_twist.py),
[gluing](scripts/check_gluing.py), independent-tower,
[integer readings](scripts/check_jet.py), [joint determinant](scripts/check_joint_determinant.py), [LCM layer](scripts/check_layers.py),
[period lifts](scripts/check_lifts.py), [local X](scripts/check_local_x.py), Möbius,
[prime-order](scripts/check_prime_orders.py), [prime-window](scripts/check_prime_window.py), [resolution](scripts/check_resolution.py), return-class and specialization
controls, checks that each refuses optimized Python, builds Curvy, runs the
[project-wide axiom audit](scripts/audit_all.lean) and checks each
topic report in `scripts/audit_*.lean`.

The audit reads Lean's imported declarations by defining module, including
the root. It rejects dependencies outside `propext`, `Classical.choice` and
`Quot.sound`, and checks that every Lean file under `Curvy/` is reachable
from the root. The topic reports print selected dependencies for inspection.
The [external RH check](docs/rh-bridge.md#verification-across-versions)
uses a separate checkout and toolchain and runs independently.

The optional [bounded power search](scripts/prime_order_search.cpp)
uses a C++17 compiler. Run `python3 scripts/check_prime_orders.py --bounded`
to reproduce both signs below $2^{57}$. The result is a computational
check of a [separate Lean premise](Curvy/PrimeOrders/Reduction.lean).

To include kernel replay, use the following command in place of the
ordinary verification run.

```sh
python3 scripts/verify.py --replay
```

The [verification record](docs/verification.md) identifies the source commit,
dependency revisions, clean build and kernel replay results. The
[six-label search](docs/six-label-gap.md#finite-checks) explains how to
regenerate the exact records and check their witnesses.

The grouped command `lake env leanchecker Curvy` previously exited with
signal 11 on Lean 4.36.0. The runner checks each component in a separate
process and replays the root with `replayFromImports`.

The [Euler product](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/EulerProduct/DirichletLSeries.lean)
and [compact finiteness of zeta zeros](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/LSeries/ZetaZeros.lean)
come from the pinned version of mathlib.
