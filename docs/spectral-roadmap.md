# Roadmap for the spectral side

The [repository roadmap](../ROADMAP.md) tracks release, arithmetic and
spectral work together. The [counting and normalization proofs](spectral-counting.md)
give a logarithmic error for the actual zero count and determine the real
scale under an explicit two-copy rotation symmetry. The verified
[joint determinant](joint-determinant.md) retains the mixed trace before
the two exterior products are formed. Simultaneous substitution at
residual depth zero gives a vanishing product in the open strip.
[Finite arithmetic support](resolution.md) gives a stable extracted
product for a supplied triple. A global coefficient construction remains open.

**Stages 1–4 are proved for the test class below.** [The contour comparison](contour-comparison.md) establishes the classical formula with multiplicities. Stage 5 now has a [verified algebraic candidate](theta-trace.md) built without a zero list. Its lattice relation equals twice the entire xi function. The [exterior complex](exterior-complex.md) derives this relation from local determinants and a Gaussian. The algebraic spectrum counted by filtration length agrees with the inclusive zeta count at every height.

The [primitive packet calculation](primitive-packet-trace.md) gives mass $\log p$ at each positive repetition. Its Laplace transform is $-\zeta'/\zeta$ for $\Re s>1$. Within this return model, agreement on a real tail forces every forward multiplier to equal one. This fixes the arithmetic input. Several choices of transverse measure still agree on time tests, and the inverse returns and real place need their own geometric derivations.

## Prime orders and shared inputs

The [order-three comparison](prime-orders.md) uses a different frequency variable
from the explicit formula. Its local tests can read the same column at $u$ and
$pu$. The [finite rows](../Curvy/PrimeOrders/SharedInput.lean) recover the
arithmetic quotient that detects exact orders. The [real calculation](../Curvy/PrimeOrders/Frequencies.lean)
propagates valuation bounds through paired slots, with the common lower
readings counted once. The transport and initial valuation estimates are inputs.

For $p\ge5$, the [local calculation on X](local-x.md) now counts the
contacts, evaluates the two-layer integral and optimizes the weight for
each flag. The [column estimate](../Curvy/PrimeOrders/Readings.lean)
uses algebraic coordinates, bounds on the errors of the two lifts and
a kernel equation. The [next arithmetic work](../ROADMAP.md#remaining-estimates-in-dependency-order)
is to derive those bounds for the actual columns and pass to completed
coordinates. The two small primes with overlapping slots remain separate.
The previous [prime-window criterion](prime-window.md) concerns zeta zeros.
An estimate for the cover measurements would need a separate argument to
control the signed prime deficit in that criterion.

## The target identity

Start with real, even $g\in C_c^\infty(\mathbb R)$ and define the entire transform
$h(z)=\int_{\mathbb R}g(t)e^{izt}\,dt$.
Use angular frequency here. For real $z$ this equals the transform of [TimeCircleTrace](../Curvy/TimeCircleTrace.lean) at $-z/(2\pi)$. Write $\psi=\Gamma'/\Gamma$.

$$
\begin{aligned}
Z(g)&=\sum_{\rho} h\!\left(\frac{\rho-1/2}{i}\right),\\
P(g)&=-2\sum_{n\ge2}\frac{\Lambda(n)}{\sqrt n}g(\log n),\\
A(g)&=\frac1{2\pi}\int_{\mathbb R}h(u)
 \left(\Re\psi\!\left(\frac14+\frac{iu}{2}\right)-\log\pi\right)\,du,\\
B(g)&=2h(i/2),\\
Z(g)&=P(g)+A(g)+B(g).
\end{aligned}
$$

Here $\Lambda(n)$ denotes the von Mangoldt function. Count each nontrivial zero with its analytic multiplicity. For $\rho=\beta+i\gamma$ the argument of $h$ is $\gamma-i(\beta-1/2)$. Replacing it by $\gamma$ would assume the central claim under investigation. The terms in $B$ come from the poles at 0 and 1 of the meromorphic completion $\pi^{-s/2}\Gamma(s/2)\zeta(s)$. Multiplying by $s(s-1)/2$ gives the entire $\xi$ and changes the bookkeeping.

This is the classical [Guinand–Weil explicit formula, equations 1–3](https://mathworld.wolfram.com/WeilsExplicitFormula.html) in the even convention. See also [DLMF §25.4](https://dlmf.nist.gov/25.4). The formal benchmark is [Curvy.Contour.guinand_weil](../Curvy/GuinandWeil.lean).

## Milestones and acceptance tests

| Stage | Deliverable | Evidence required to advance |
| --- | --- | --- |
| 1. Define the test interface | A Lean module linking angular frequency, both time orientations, pole evaluations and the existing finite prime sum | Prove the factor of two, sign and centering. Pass the four windows below. |
| 2. Complete the real-place term | A convergent digamma integral and a derivation from the completed logarithmic derivative | Derive the factors $1/(2\pi)$, $1/4$, $u/2$ and $-\log\pi$. Verify the pole signs by residues. |
| 3. Control the zero sum | A multiplicity-aware sum with an explicit truncation estimate | Prove absolute convergence from strip decay and a zero-count upper bound. Show stability as the height cutoff grows. |
| 4. Prove the classical comparison | A Lean theorem giving $Z=P+A+B$ for the chosen test class | Discharge analytic hypotheses including the contour limit. Audit for assumptions of RH, simplicity or the target formula itself. |
| 5. Construct the global spectral candidate | A space, domain, evolution and trace defined independently of the zero list | Reproduce the same functional on the full test class, including the real place and blank prime windows. Verify multiplicity and exclude extra spectrum. |
| 6. Investigate positivity | A geometric form and a precise route from its positivity to the location of the zeros | Prove positivity on the required full domain and justify every completion and limit. Record any RH-equivalent step as open until proved. |

## Next work package

[GeometryTrace](../Curvy/GeometryTrace.lean) proves the identity for every real smooth compact test, including asymmetric tests. The four windows and joint exhaustion check pass. The spectrum and multiplicities are algebraic. No topology or Hilbert completion is assumed.

The [exterior complex](exterior-complex.md) implements the two orientations using dual refinement maps. Analytic continuation of either exterior determinant product with its Gaussian factor yields the same degree-one quotient. The first projection also recovers the two boundary characters. The common comparison uses the reciprocal determinant convention and the centered half-density.

[Two-copy rotations](../Curvy/RealStationary.lean) force a normalized differentiable profile to have Gaussian shape. [Gluing](../Curvy/RealGluing.lean) the two exterior equations with nonzero output fixes the width, implies Fourier self-duality and excludes the [symmetric multiplier](../Curvy/ExteriorControl.lean) that adds a spectral point at 2. The right exterior equation alone permits any positive width.

**Four-face comparison.** [One simultaneous return per prime](four-faces.md) now gives both exterior Euler products, the same theta quotient, the signed trace for asymmetric tests and the mixed four-face test. Independent refinements of prime sets and precision work for a fixed diagram. Forgetting the mixed data loses the arithmetic test whenever one label has a repeated prime factor.

**Relative residues.** [The shifted profile](../Curvy/ReturnClasses/Shifts.lean) reconstructs every relative residue and commutes with normalized averaging across cap refinements. The source of the marks, global restriction, the rotation symmetry at the real place, a Hilbert completion and positivity remain open.

### One-sided arithmetic windows

[The prime-window proof](prime-window.md) gives a second way to test spectral energy. It starts from a signed trace on a compact kernel with corners. It evaluates the prime sum directly and proves a Laplace identity in an absolute convergence region. This keeps the smooth contour theorem’s domain unchanged.

1. [`violations`](../Curvy/PrimeWindow/Criterion.lean) proves that a zero to the right of $\theta>0$ forces $G(y)>y^\theta$ somewhere in every sufficiently late $[Y,Y^{3/2}]$. Thus the arithmetic upper bound for every $\theta=1/2+\varepsilon$ on arbitrarily late windows implies RH and the one-step energy upper bound at all spectral cutoffs.
2. [`upper_iff_grid`](../Curvy/PrimeWindow/Grid.lean) reduces that arithmetic input to a finite set of real comparisons for each window. The proof handles the loss from flooring the weights by decreasing the allowance and moving to a later window.
3. [`squeeze` and `auxiliary_cost`](../Curvy/PrimeWindow/Determinant.lean) show that the prescribed divisor already attains the minimum ordinary cost in the tested class of integer matrices.

[Signed LCM layers](layer-blocks.md) extend this comparison to integer samples alone. For every positive cap $m$, the centered sum $E_m(N)$ is $o(N)$ uniformly as $N/m$ grows. The proof uses the ordinary prime number theorem at bounded caps. At $N=n^3$ and cap $n$, prime squares cost $(2+o(1))n^2$ and higher powers together cost $o(n^2)$. Lean proves the resulting [prime-only condition](../Curvy/PrimeWindow/PrimeBlocks.lean) equivalent to the original arithmetic premise, after quantifying over allowances and thresholds.

**Next objective.** [Control the change in the prime deficit](../ROADMAP.md#next-experiment-on-prime-increments) across adjacent samples. The one-sided $n^{2+\varepsilon}$ bound on arbitrarily late whole blocks remains open here. Extensions to Dirichlet characters and a global derivation of the weights are separate research questions.

## Completed first Lean work package

[Signed returns and convergence](spectral-tests.md) and the [contour comparison](contour-comparison.md) record the completed work.

Module `Curvy/SpectralTests.lean`. Reuse [CompactPrimeTests](../Curvy/CompactPrimeTests.lean), [LocalDilation](../Curvy/LocalDilation.lean) and [PacketPrimeTrace](../Curvy/PacketPrimeTrace.lean).

1. Define the two-sided arithmetic term at $n\ge2$ as $-\Lambda(n)(g(\log n)+g(-\log n))/\sqrt n$. Prove equality with `primeTestTerm` for even tests. This uses both orientations exactly once.
2. Reindex by $n=p^m$ using the existing injectivity and range results. Prove the symmetric version of finite support stabilization for $\operatorname{supp}g\subset[-R,R]$, with cutoff $\lfloor e^R\rfloor$.
3. Derive the centered coefficients from the two raw masses $L$ and $Lp^{-m}$ by multiplying the signed time distribution by $e^{-t/2}$ and applying the prime-side sign. Both directions then give $-L p^{-m/2}$. The scalar packet itself gives $L$ in both directions. Deriving the missing inverse factor from a transverse operator is an explicit dependency of stage 5.
4. Introduce the complex transform and prove its restriction to the real axis agrees with the existing Fourier convention. Give the pole evaluations separate names so they cannot disappear into a fitted constant.

Use smooth even tests supported near the indicated pair of times, with value one at the centers. Isolating windows must exclude all other prime powers.

| Time support | Expected $P(g)$ | What the test catches |
| --- | ---: | --- |
| Strictly inside $(-\log 2,\log 2)$ | $0$ | Spurious short returns and leakage from time zero |
| Near $\pm\log 2$ | $-\sqrt2\log 2$ | Sign, normalization and orientation |
| Near $\pm\log 4$ | $-\log 2$ | Using repetition length in place of primitive length |
| Near $\pm\log 6$ | $0$ | Incorrect contributions from composite integers with distinct prime factors |

The gap tests constrain $P$ alone. There the full equality reads $Z=A+B$. A test with $g(0)\ne0$ is essential for detecting an incorrect constant in the gamma term.

## Analytic work and independent numerical checks

**Real place.** Lean verifies the logarithmic derivative, pole residues and a linear bound sufficient for Schwartz integrability. The contour proof pairs the vertical sides and derives the measure normalization. [`Counting.density_estimate`](../Curvy/CountingGamma.lean) bounds the density's error from $\log(t/(2\pi))$ by $17/t$ for $t\ge2$. The scale calculation uses continuation of the standard completed function. A derivation directly from global dynamics remains open.

**Zeros.** [ZeroTail](../Curvy/ZeroTail.lean) retains both signs and counts any real zero once with its analytic order. [JensenCount](../Curvy/JensenCount.lean) proves an explicit $O(T\log T)$ upper bound and truncation error $O_g(\log R/R^2)$ using three derivatives. For a numerical enclosure also bound the test integral defining $C_3(g)$, verify completeness of the supplied zeros and control quadrature. For the zero count, the horizontal argument estimate uses the net change along the edge and needs no uniform spacing of ordinates.

**Counting control.** [`Counting.off_bound`](../Curvy/RiemannVonMangoldt.lean) supplies the estimate required by [CountingLaw](../Curvy/CountingLaw.lean). The result is

$$
N(T)=\frac{T}{2\pi}\log\frac{T}{2\pi}-\frac{T}{2\pi}+O(\log T).
$$

Here $N$ counts positive heights through $T$, with multiplicity. [`Descent.spectralCount_eq`](../Curvy/SpectralCounting.lean) gives pointwise equality for the exterior quotient. Any operator realization would still have to establish its own spectral comparison.

**Numerical comparison.** For each fixed test save its definition, arithmetic cutoff, independently sourced zero data and completeness range, precision, gamma quadrature error, zero-tail bound and residual $Z-P-A-B$. Repeat with increased precision and height. A certified discrepancy excludes the implementation or model under test. An interval containing zero passes that test only. Add synthetic off-line quartets and repeated zeros to catch code that discards real parts or multiplicity.

## Geometric construction and rejection criteria

Start with the primitive presentation and retain orbit time. The [packet comparison](primitive-packet-trace.md) gives two controls. The ordinary suspended dyadic packet has trace one even between returns. The full time-circle cohomology has alternating trace zero after averaging. Neither reproduces the scalar return distribution.

For each candidate, specify the coefficient functor, support condition, maps between primes, real-place contribution, operator domain and trace prescription before comparing with zeros. Show that any regularization has a uniquely determined limit under the admissible refinements. A fitted cutoff is particularly dangerous here because the [scalar exhaustion theorem](higher-cohomology-and-support.md#7-cutoff-dependence) permits arbitrary integer sequences.

Reject an ordinary discrete spectral model with infinitely many distinct frequencies in a bounded window, or a counting function of only linear growth. Reject a candidate that changes the verified forward weights, gives an incorrect inverse factor, or adds a contribution at $\log 6$. For a proposed spectral determinant, prove the trace-to-determinant relation and identify its divisor with the completed zero divisor including orders. Check possible cancellations between graded components. Even tests see only the symmetrized distribution, so prove the relevant symmetry or extend to general tests before claiming full spectral identification.

## Positivity and the RH boundary

The [one-step energy calculation](arithmetic-relations.md#the-open-direction)
proves that the excess over the initial energy is nonnegative and
nondecreasing. Arbitrarily small absolute excess on arbitrarily large
whole height windows is equivalent to RH. The [finite signed sums](return-growth.md)
give another equivalent target without a list of zeros.

The [RH interface](rh-bridge.md) proves the finite-window isometry criterion and a simplicity obstruction for the full algebraic quotient. Separate two goals. Oscillation on every character amounts to RH. Separating all cohomology classes by positive forms satisfying the generator adjoint identity also requires simple zeros. A natural next target is the space of evaluations modulo their common kernel, with multiplicity carried separately by the associated graded layers. Construct and check any completion before asserting self-adjointness.

Take real $f$ smooth and compactly supported with $\int f(t)e^{\pm t/2}\,dt=0$ and set $g=f*\widetilde f$ with $\widetilde f(t)=f(-t)$. The pole terms vanish. Study the form $P(g)+A(g)$ using [Weil's positivity criterion](https://mathworld.wolfram.com/WeilsExplicitFormula.html). Positive matrices on finite test families give reproducible controls. Extending the conclusion to every admissible test is the RH-level problem.

An operator approach has the same burden. A self-adjoint operator with spectrum proved to equal the full parameters $(\rho-1/2)/i$ would force them to be real. Assigning eigenvalues from tabulated ordinates discards the very information needed for that conclusion. Keep the construction independent and identify exactly which implication remains conjectural at each release.
