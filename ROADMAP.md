# Completing Curvy

**First release goal.** A reader can build the pinned project, find the exact Lean statement behind each headline result, reproduce the controls and identify every assumption still needed. The current comparison results are substantial enough to review now. An independent proof of abc or RH is outside the release criteria.

**Research goal.** Construct a coefficient system in which one operation recovers the existing spectral trace and another detects exact additive compatibility. The central test is whether the relative positions of the two returns survive passage from finite residue labels to global sections.

**Current position.** The [joint determinant](docs/joint-determinant.md) and [resolution and support](docs/resolution.md) results complete the two finite comparison stages. For fixed arithmetic data, extracting local coefficients gives an eventually exact product. Direct simultaneous evaluation of the unmodified depth-zero factors gives zero throughout the open strip.

**Six-label result.** [Stage 3A](docs/six-label-gap.md) has a negative answer. Even the least compatible gap can exceed every fixed multiple of $\Delta^{1/4}$ with all six labels distinct. At sufficient precision the mixed determinant recovers the same minimum.

**Spectral result.** [Stage 3B](docs/spectral-counting.md) gives an unconditional $O(\log T)$ error for the inclusive zero count and an exact comparison with the algebraic spectrum. A normalized differentiable profile with a rotation-invariant product admits nonzero gluing exactly at the standard Gaussian.

**First result in stage 4.** [A shared coordinate](docs/shared-label.md) gives an exact finite obstruction. With unit endpoint coefficients, the cokernel has order $\gcd(m,n)$ for residual moduli $m,n$. Testing the two faces independently can miss this obstruction.

**Four faces.** The [simultaneous return](docs/four-faces.md) supplies one spectral factor per prime and a mixed coefficient that detects all four congruences. The primitive trace gives exactly the optimizer's gap set. The unmarked data can decide the test for all positive primitive candidates only in the squarefree case, when every candidate passes.

**Relative marks.** [Shifted mixed coefficients](Curvy/ReturnClasses/Shifts.lean) recover the unique relative residue on all four faces. Independent cap refinements preserve the profile after normalized averaging, including at depth zero.

**Prime windows.** The [one-sided criterion](docs/prime-window.md) now links the signed trace to Mathlib’s RH. At a proposed window it is enough to check a finite grid of factorial and LCM comparisons with real thresholds, allowing a smaller exponent allowance and later windows. The proof that suitable windows exist for every allowance remains open.

**Integer blocks.** [The LCM layer calculation](docs/layer-blocks.md) reduces the same arithmetic premise to a sum over primes at integer indices. Removing repetitions from the layers of $(n^3)!$ costs $(2+o(1))n^2$ in the logarithm. Squares account for the leading term. The uniform estimate obtained here is $o(n^3)$.

**Exact prime orders.** [Stage 6](#6-price-exact-prime-orders) recovers primes of order three, computes the two complex fibres and checks how the measured costs enter height bounds. A sieve gives primitive sums of unbounded height at selected product one. This rules out dropping the arithmetic domain restriction.

**Local cost on X.** The [new calculation](docs/local-x.md) proves the contact counts over the algebraic closure of $\mathbb Q_p$, evaluates the isolated integral and proves the sharp uniform slope for the data $c=m,d=m-1$. At $p=5$, keeping an extra unit of depth at order five changes the next two increments in opposite directions.

**Period lifts.** The [first-order construction](docs/period-lifts.md) now produces the coefficients and both completed column ranges. The two-layer isolated formula at the measured flags is exact with the order-dependent floor. The shared bounds use the same Witt input at the lower and upper slots.

**Global integer outputs.** [Stage 7](#7-match-integer-outputs-across-primes) identifies the exact integer class of a balanced Witt reading, realizes the three peak conditions with one shift and detects the class in the mixed return determinant. The uniform small-gap target fails on a positive proportion of consecutive sums. The result tests a single balanced slot with locally chosen inputs.

**Next Lean task.** Derive the local chart data on D and at 2 and 3. Use a single mark throughout each group of slots. The [global upper bound](Curvy/PrimeOrders/Integrated.lean) remains independent.

**Parallel spectral task.** Compute the change in the prime sum from $n$ to $n+1$, keeping the new layer separate. Test whether estimates on these changes can control the positive deficit across a whole block. The required bound is $n^{2+\varepsilon}$ for every positive $\varepsilon$ on arbitrarily late blocks.

**Frobenius representations.** [Stage 8](#8-frobenius-on-prime-circles)
connects the label complex and both local exterior determinants through a
finite group representation. The next arithmetic test is to derive the
Frobenius labels of the cubic $x^3-4x+1$ in Lean and handle its ramified
prime. The additive and prime-window estimates above remain separate.

## Work order

| Priority | Deliverable | Dependencies | Completion test |
| --- | --- | --- | --- |
| 0 | Review and release the verified comparison library | Current research branch | A clean checkout reproduces the release record and each major claim has a reviewed proof or scope note. |
| 1 · proved | Joint determinant of two marked returns | Existing finite matrices | Both axes recover the original factors. The mixed coefficient recovers the companion test. |
| 2 · proved | Compatible reduction and arithmetic support | Existing additive quotient, then 1 for the determinant comparison | The same marked observation survives changes of resolution with a proved normalization. |
| 3A · disproved | Subpower estimate for six distinct labels at independent levels | Companion optimizer, then 1 and 2 for detection | A counterfamily defeats every exponent through $1/4$ after minimization. |
| 3B · proved for the stated dynamics | Zero counting and real-place normalization | Contour and exterior modules | Prove the unconditional count and distinguish the Gaussian from the twist under a specified local symmetry. |
| 4 · proved for supplied diagrams | Four-face comparison | 1, 2, 3A and 3B | One return per prime gives the exterior comparison and mixed test with independent refinements. |
| 4 · proved locally | Relative residues | Simultaneous mixed coefficient | Recover the shift and commute with independent cap refinements. |
| 4 · open | Intrinsic marked coefficients | Four-face comparison and real-place work | Derive the marks, support and real action. Retain the relative residues through global restriction. |
| 5 · proved | One-sided criterion and determinant comparisons | Signed returns, disk estimates and the additive lattice | Prove the implication to RH, the finite grid reduction and the limitation of matrix powers. |
| 5 · proved | Layer updates, uniform comparison and integer blocks | Factorial split, rounding and the prime number theorem | Account for all four corrections, derive the prime-only test and compute the cost of repeats. |
| 5 · open | Arithmetic lower estimate | Prime-only blocks | Produce passing blocks for every positive allowance beyond every threshold. |
| 6 · proved | Exact orders, finite rows, covers and counterfamily | Stages 2 and 4, the three sites | Determine the fourth-resolution product and exhibit arbitrarily high multiplicity with empty selected support. |
| 6 · proved | Local fibres and isolated integral on X | Good primes, prescribed contact and derivative data | Prove the three-plus-three contact count, the sharp limiting increment, the loss on the other sites and the finite sum lower bound. |
| 6 · proved | Isolated first-order readings | Integral Fontaine map and completed columns | Realize the rational scales and compute the exact real supremum at measured flags. |
| 6 · proved for given chart data | Shared slots | Contact, coefficient floor and common lower kernel | Derive the four-term bound and the two-layer bound at zero weight directly on Witt inputs. |
| 6 · conditional | Height bounds and refined cost | Normalized measurements on both covers | Recover the three numerical bounds and retain a quarter of the extra saving at the largest term. |
| 6 · open | Independent comparison | Local readings and a global height inequality | Prove the measurement hypotheses for 3-full primitive sums. Verify the remaining power exclusions separately. |
| 7 · proved | Integer outputs and the mixed trace | Balanced columns, shift sieve, joint determinant | Recover one class modulo $abc$, attain the peaks at all support primes and recover reuse by averaging over $D$ marks. |
| 7 · disproved | Uniform subpower gap for these outputs | Factorial estimate and three odd scales | For every fixed $B>0$ some primitive triple forces $\lvert g\rvert>BD^{1/4}$ even allowing both orientations. |
| 8 · proved for supplied classes | [Frobenius circles](docs/frobenius-circles.md) | Primitive packets, two labels, exterior determinants | Recover the same power trace by averaging and cancellation. Prove the local determinant, convergence on both sides, Dirichlet specialization and scalar comparison. |
| 8 · proved in two examples | [Cubic classes and a twisted trace](docs/cubic-twisted-trace.md) | Stage 8, arithmetic Frobenius and Dirichlet continuation | Compute the fixed line at 229. Match the two packet sums to a cohomological trace on every clear finite rectangle for a nonprincipal primitive character. |
| 8 · open | Beyond finite contours | Twisted trace, analytic estimates | Bound the horizontal integrals as height grows. A completed trace for the rank-two cubic representation also needs its own continuation. |

Continue the release review alongside research. Keep the two comparisons in stage 4 separate from any claim that their common inputs arise intrinsically.

## 0. Finish the first release

The [verification record](docs/verification.md) identifies the tested source tree and the exact checks on [draft PR #1](https://github.com/LadyElinor/Curvy/pull/1). Review and release decisions remain separate from technical verification.

Review the draft in six passes. For each pass check that the public claim follows from the cited hypotheses, including the signs, multiplicities and scope of any limiting argument.

| Review area | Established in the branch | Boundary to preserve |
| --- | --- | --- |
| [Prime circles](Curvy.lean), [packets](docs/primitive-packet-trace.md) and [radical towers](docs/independent-radical-towers.md) | Frequency mismatch, forward coefficients and obstructions for specific transverse models | The full arithmetic space and its support functor still require a construction. See the [formalization boundary](docs/cohomology-verification.md). |
| [Contour comparison](docs/contour-comparison.md) and [exterior complex](docs/exterior-complex.md) | The explicit formula, theta quotient, algebraic spectral multiplicities and graded trace | The local rotation symmetry is supplied. A Hilbert completion and trace-class evolution have separate proof obligations. |
| [Companions](docs/companions.md) and [four sums](docs/companion-gluing.md) | Exact addition, primitive determinant spectrum, common shifts, finite optimization and the [six-label obstruction](docs/six-label-gap.md) | Controlling the first coordinate leaves the minimum relative gap $c/D$ unchanged. |
| [Return classes](docs/return-classes.md) and [energy](docs/arithmetic-relations.md) | The joint determinant detects reuse. Its extracted product stabilizes for fixed arithmetic data. Reflection gives a lower bound on energy. | The two separate determinants forget the marks. The matching energy upper bound is RH-equivalent. |
| [Prime windows](docs/prime-window.md) and [integer blocks](docs/layer-blocks.md) | The arithmetic premise implies RH. The quantified prime-only test is equivalent to that premise. | Keep $o(n^3)$ separate from the open one-sided $n^{2+\varepsilon}$ estimate. The proof covers zeta alone. |
| [Prime orders](docs/prime-orders.md) | The [local geometry and integration](docs/local-x.md) are unconditional. Check the explicit error laws and column bounds before interpreting the isolated integrals as gains in the arithmetic height inequality. | Keep the external manuscript, the finite computation and Lean’s assumptions separate. Curvy supplies no proof of the full spectral height inequality or Beal’s conjecture. |

### Release checklist

- [x] Record a candidate commit and the pinned [Lean](lean-toolchain) and [Mathlib](lake-manifest.json) revisions. Build it from a clean checkout and retain the command log.
- [x] Run the ordinary suite on changes and the full replay for the candidate. Automate these checks or attach the corresponding logs to the release review.
- [x] Verify that every component is reachable, all topic reports pass, optimized Python refuses the controls and the [axiom audit](scripts/audit_all.lean) accepts only the three listed axioms. Keep the [external RH comparison](docs/rh-bridge.md#verification-across-versions) separate.
- [ ] Complete the six review passes, resolve any findings and make a merge decision. Recheck the README and PR description at the final head. Tag the reviewed tree only after checking what reached the default branch.

~~~sh
lake exe cache get
python3 scripts/verify.py --replay
~~~

The [runner](scripts/verify.py) includes the ordinary suite, replays each component separately and replays the root from its imports. For each new proof, import it through the root, add the appropriate theorem report and register any new control in the runner.

## 1. Retain the mixed coefficient

[no_recovery](Curvy/ReturnClasses/Pencils.lean) rules out recovering the cross-trace from the two separate determinant functions. [JointDeterminant](Curvy/ReturnClasses/JointDeterminant.lean) keeps both operators in one determinant before specializing either variable.

- [x] Prove both axes of $F=\det(I-XR_u-YR_v^{\mathsf T})$ and specialize them to the original marked forward and reverse determinants.
- [x] Prove the [general coefficient identity](Curvy/ReturnClasses/MixedCoefficient.lean) and $1-[XY]F=p\,\operatorname{tr}(T_uT_v^{\mathsf T})$. Recover [scored_determinant](Curvy/ReturnClasses/Arithmetic.lean) and [mixed_gluing](Curvy/ReturnClasses/Pencils.lean) by extracting each local coefficient before multiplying.
- [x] Check coincident and unequal marks, trivial depth and simultaneous relabeling. Show that multiplying the separate determinants fails the coincident-mark test. Preserve the exact [eight-row example](docs/joint-determinant.md#exact-small-cases).
- [x] Prove [product_zero](Curvy/ReturnClasses/JointDepthZero.lean). At residual depth zero the unmodified simultaneous product converges to zero for $0<\Re s<1$, for arbitrary marks at every prime.

## 2. Explain resolution and support

- [x] Construct [reduction maps](Curvy/ReturnClasses/Resolution.lean) on the two cochain groups and degree-one quotients. Prove composition and the unique matching lift. For $B_d(u,v)=\operatorname{tr}(T_uT_v^{\mathsf T})$, prove the following equality for all $k\ge0$.

$$
 B_d(u,v)=\frac{1}{p^k}\sum_{j=0}^{p^k-1}B_{d+k}(u,v+jp^d).
$$

- [x] Form [the quotient](Curvy/ReturnClasses/ArithmeticSupport.lean) $A_k/NA_k$ with $N=abc$ and $A_k=\mathbb Z/p^k\mathbb Z$. Prove that its size is $p^{\min(k,v_p(N))}$ and that two consecutive equal sizes certify stabilization. Recover the support, transport the marked map and give absent primes the unit factor.
- [x] Recover the radical, residual multiplicity and reuse predicate for the same triple after refinement. For $1+8=9$ prove scores 12 and 0 at marks $(8,20)$ and $(8,9)$ for every $k\ge3$. Count incidences in diagrams and distinct primes in the radical.
- [x] Prove [eventual equality](docs/resolution.md#two-limits-for-a-fixed-triple) under joint refinement of the precision and finite prime sets for a fixed triple. Averaging is over the second mark. It does not assume the [projection](Curvy/ReturnClasses/Projection.lean) commutes with the forward operator.

**Remaining dependency.** The quotient construction still takes $N$, the two marks and the common basis as inputs. Stage 4 must explain why the same global construction supplies them.

## 3A. Resolve the unrestricted six-label question

For a [chain](Curvy/Companions/Chain.lean) with six pairwise distinct values $a,b,d,c=a+b,e=b+d,f=a+b+d$, set $\Delta=\operatorname{rad}(abcdef)$. Let $g(q)$ minimize $z/d-x/a$ over positive, primitive, compatible assignments at independently chosen positive levels. The proposed bound was

$$
\forall\varepsilon>0\ \exists C_\varepsilon>0\ \forall q,\qquad
g(q)\le C_\varepsilon\Delta(q)^\varepsilon.
$$

- [x] [Define the minimum](Curvy/Companions/MinimumGap.lean) using [bounded_optimum](Curvy/Companions/Search.lean) and prove that the optimal integer score divided by $abd$ gives $g(q)$. Use [levels_iff](Curvy/Companions/Completion.lean) to check both congruence and parity.
- [x] Formalize the [six-label benchmark](Curvy/Companions/GapExamples.lean) $g(1,63,17)=120/17$. Extend the [existing exhaustive checks](scripts/check_gluing.py) to track optimal gaps against $\Delta$ at increasing cutoffs. Retain the exact inputs, levels and witness for [each record](docs/gap-records.json) through total 256. Keep $(1,31,3)$ at $2/3$ and the repeated-label case $(1,31,1)$ at $16$ as controls.
- [x] [Disprove the estimate](Curvy/Companions/Distinct.lean) **after minimization**. For $(t^2,1,2t)$ with $t=2^{3^{k+1}}$, the minimum is at least $(t+2)/4$ while $3^k\Delta\le24t^4$. Thus $g^4/\Delta$ is unbounded. [Equality in the lower bound](Curvy/Companions/SharpGap.lean) holds exactly when both intermediate sums are squarefree.
- [x] Transfer the counterexample to the [mixed determinant test](Curvy/ReturnClasses/DetectedGaps.lean) at every sufficiently high precision for each fixed diagram.

The [proof and records](docs/six-label-gap.md) distinguish the theorem from the finite enumeration. The family shares a prime between the endpoints, as allowed by the four face conditions. Stronger coprimality assumptions and upper bounds for larger exponents are separate questions.

## 3B. Complete the spectral benchmarks

Follow the [spectral plan](docs/spectral-roadmap.md) for the analytic details.

- [x] Prove [`Counting.off_bound`](Curvy/RiemannVonMangoldt.lean) and transfer the same bound to every $T\ge4$, including the full endpoint multiplicity. The [proof](docs/spectral-counting.md) gives $O(\log T)$ error and both leading coefficients.
- [x] [Count the exterior spectrum](Curvy/SpectralCounting.lean) using only nonunits and filtration lengths. Compare it pointwise with the zeta count and prove every fixed finite collection of circles eventually undercounts both.
- [x] [Derive the Gaussian equation](Curvy/RealStationary.lean) from rotation invariance of two copies of a normalized differentiable profile. [Use both exterior equations](Curvy/RealGluing.lean) to fix the scale, derive Fourier self-duality and exclude [`extra_point`](Curvy/ExteriorControl.lean). Check that every positive width works on the right alone.

**Remaining dependency.** The selection theorem assumes the two-copy rotation action and uses continuation for the standard completed function. An intrinsic theory must justify the action and nonzero gluing from its own data.

## 4. Test one global construction

- [x] Build the [two-face complex](Curvy/ReturnClasses/Shared.lean) on a single middle residue. Prove that translating it changes both restrictions by one coboundary. Compute the trace of the two diagonal operators on this common basis, including the kernel multiplier. Prove stability under independent increases of precision.
- [x] [Identify the cokernel](Curvy/ReturnClasses/SharedCRT.lean) at unit endpoints and test [two examples](docs/shared-label.md). For $(1,8,19)$ the two separate tests can succeed while the shared one fails. For $(8,1,8)$ the two primes 2 and 3 give four lifts per successful period.
- [x] [Eliminate the middle coordinate](Curvy/ReturnClasses/Endpoints.lean) in all four congruences, including nonunit cases. Compute the kernel and cokernel orders. Recover [all positive primitive gaps](Curvy/ReturnClasses/PrimitiveTrace.lean), the parity criterion, finite optimum and both lower bounds.
- [x] Group incidences in a [single block at each prime](Curvy/ReturnClasses/PrimeBlock.lean). Prove one spectral factor per axis and recover the full mixed test. Check [exterior cohomology, asymmetric tests, the blank window and simultaneous limits](Curvy/ReturnClasses/BlockExterior.lean).
- [x] [Classify loss of information](Curvy/ReturnClasses/SpectralLoss.lean) on positive primitive candidates and verify a collision with fixed endpoints.
- [x] [Reconstruct the relative marks](Curvy/ReturnClasses/Shifts.lean) by shifting the second input. Prove that averaging over all independent lifts commutes with the four-face restriction. A depth-zero coordinate contributes 1. Distinguish middle values 44 and 9 at fixed endpoints.
- [ ] Construct the global restriction maps that retain these data. Derive the local marks and real symmetry from the proposed source and check the three requirements below.

The checks above start with a supplied diagram. An intrinsic global claim requires three further checks.

- **Arithmetic.** The finite restriction gives the four-face test, including the [repeated-label lower bound](Curvy/ReturnClasses/Repeated.lean) and the [six-distinct-label obstruction](Curvy/ReturnClasses/DetectedGaps.lean). Prove where the marks and depth rule come from.
- **Spectral.** Forgetting the marks recovers the [exterior quotient](Curvy/ExteriorCohomology.lean) and [signed trace](Curvy/ExteriorTrace.lean), including both boundary terms, the real place and analytic orders. Test asymmetric smooth compact inputs and the blank prime window around $\log 6$.
- **Limits.** Specify admissible refinements and prove the result is independent of their order. Use [arbitrary exhaustion](Curvy/SectorCutoffs.lean) as a rejection test. If this fails, give two admissible refinements with incompatible answers and state exactly which model they exclude.

## 5. Test the one-sided prime bound

The [prime-window guide](docs/prime-window.md) has the exact quantifiers, sign convention, proof outline and reproducible finite controls. Track the following claims separately.

- [x] [Identify the arithmetic test](Curvy/PrimeWindow/Test.lean) on packets and marked returns, including endpoints and the sign reversal. No smoothness assumption is used at the corners.
- [x] [Prove the analytic implication](Curvy/PrimeWindow/Criterion.lean). An individual zero with real part greater than $\theta>0$ forces a violation in every sufficiently late window. The proof checks the [poles](Curvy/PrimeWindow/Poles.lean) and the [Laplace identity](Curvy/PrimeWindow/Laplace.lean) for the actual sum.
- [x] [Iterate the integral lifts](Curvy/PrimeWindow/Iteration.lean), compare them to the finite block powers and compute the exact divisibility of differences and Vandermonde determinants.
- [x] [Compute the determinant](Curvy/PrimeWindow/Factorial.lean) as a complementary factor of $N!$. Prove the [rounding error](Curvy/PrimeWindow/Rounding.lean), the [integer determinant inequality](Curvy/PrimeWindow/Determinant.lean) and the [finite grid criterion](Curvy/PrimeWindow/Grid.lean).
- [x] [Test the companion lattice](Curvy/PrimeWindow/Companion.lean). Restriction to the divisor rows beyond the primes recovers residual multiplicity. Positive matrix powers preserve the normalized height question with the same constant.

### Next arithmetic checks

- [x] Prove the [adjacent update](Curvy/PrimeWindow/Adjacent.lean) on both sides of the factorial split, including empty and saturated caps and the exact exponent at a prime power.
- [x] Separate [the smooth term](Curvy/PrimeWindow/Centering.lean) from the signed Chebyshev error. Prove [uniform bounds](Curvy/PrimeWindow/LayerComparison.lean) for the factorial, harmonic, endpoint and rounding corrections.
- [x] Derive [$E_m(N)=o(N)$](Curvy/PrimeWindow/Uniform.lean) as $N/m$ tends to infinity, with one threshold for all positive $m$. Use the ordinary prime number theorem at a fixed cap, then change caps.
- [x] Replace the real grid by [integer blocks](Curvy/PrimeWindow/CubeWindows.lean). Compute the [quadratic contribution of squares](Curvy/PrimeWindow/Repetitions.lean) and prove the [prime-only criterion](Curvy/PrimeWindow/PrimeBlocks.lean). Test passing and failing finite blocks with [outward rounding](scripts/check_layers.py).
- [ ] Establish the required one-sided bound independently, or identify a specific obstruction to the proposed estimate. A finite sample or an identity with `Upper` does not settle the estimate.

### Next experiment on prime increments

Put $A(n)=n^3 H_n-\sum_{j=1}^n\theta(n^3/j)$, with $H_n$ the harmonic number. The new target is $A(n)\le n^{2+\varepsilon}$ throughout arbitrarily late integer blocks. The following steps are proposed.

1. Derive the adjacent-index identity below in Lean and check it against direct primorial products. Separate the new layer at $(n+1)^2$ from the existing $n$ layers.

$$
A(n+1)-A(n)=((n+1)^3-n^3)H_n+(n+1)^2-\theta((n+1)^2)
-\sum_{j=1}^{n}\big(\theta((n+1)^3/j)-\theta(n^3/j)\big).
$$

2. Measure repeated contributions from the same prime across these short intervals. Keep their signs and multiplicities. Use the observed pass at 24, failure at 25 and pass at 26 with $\varepsilon=1/4$ to reject tests based on monotone success.
3. Seek a lower bound for the cumulative signed increments of the prime sum together with a bound at the first index. Give explicit losses for both. A proof must work for every requested allowance and every starting threshold. Keep the independent source of the marks in stage 4 open.

An arbitrary nonzero integer determinant divisible by the prescribed product has absolute value at least that product. The diagonal experiment attains equality for every mark. Any new estimate based on matrices needs an independent bound on their ordinary size. The arithmetic grid and the global coefficient problem in stage 4 can be investigated independently.

## 6. Price exact prime orders

The [proof guide](docs/prime-orders.md) gives the statements and test commands. For $N=abc$ write $P(N)$ for the product of primes at least five of exact order three. A 3-full term has every prime exponent at least three. The integer one qualifies.

- [x] Recover every exact order using the next resolution and [partition the radical](Curvy/PrimeOrders/Orders.lean). Recover $P$ directly from [shared column outputs](Curvy/PrimeOrders/SharedInput.lean).
- [x] Compute the [slot overlaps and paired readings](Curvy/PrimeOrders/Frequencies.lean) under the stated transport bounds. Verify the dyadic gain and correct double counting at the third slot.
- [x] Construct the two [complex fibres](Curvy/PrimeOrders/Covers.lean) over $-a/b$ and identify the [six rational flags](Curvy/PrimeOrders/Flags.lean). Test the equations over finite fields without assuming that every fibre splits.
- [x] Derive the [pair and clean-pair estimates](Curvy/PrimeOrders/Pairs.lean) and the [total and refined estimates](Curvy/PrimeOrders/Total.lean) under the stated comparisons. Relate the retained cost to the companion gap.
- [x] Prove $c\le P(N)^4$ independently when $N\le P(N)^8$. Rule out a bound depending only on $P(N)$ for all primitive sums with the [two-residue sieve](Curvy/PrimeOrders/Sieve.lean) and [exact counterfamily](Curvy/PrimeOrders/Obstruction.lean).
- [x] Separate the [three premises for Beal](Curvy/PrimeOrders/Reduction.lean) and run the [two-sign finite control](scripts/prime_order_search.cpp). Prove the implication from Beal to Fermat inside the pinned toolchain.

### Good primes on X

- [x] Lift the four branches over the algebraic closure of $\mathbb Q_p$. Prove the [determinant contact](Curvy/PrimeOrders/Contacts.lean) and [counts](Curvy/PrimeOrders/FibreMean.lean). Compute the [side loss](Curvy/PrimeOrders/SideBranches.lean) at orders three and above.
- [x] Maximize the [isolated integral](Curvy/PrimeOrders/Optimum.lean) with $c=m,d=m-1$. Prove the [four-to-five step](Curvy/PrimeOrders/LocalArithmetic.lean) and the sharp [limiting increment](Curvy/PrimeOrders/Increments.lean). The increase exceeds $0.1162793130\log p$ at every step from order three.
- [x] Under the [two error laws](Curvy/PrimeOrders/Coefficients.lean), prove the first-order bounds at [measured flags](Curvy/PrimeOrders/FlagBounds.lean) and [zero weights](Curvy/PrimeOrders/ZeroWeights.lean). Derive the [product bound](Curvy/PrimeOrders/Readings.lean) from the column bounds and kernel equation.
- [x] Keep the [full-depth test](Curvy/PrimeOrders/FullDepth.lean) separate. At $p=5$ its four-to-five increase exceeds $0.152218164\log 5$, but the five-to-six increase is below $0.09254\log 5$.
- [x] Sum the ordinary optimized tests and [retain the fifth-order contribution](Curvy/PrimeOrders/Integrated.lean). The lower bound is unconditional on 3-full sums. The height consequence needs §7 estimates and an upper bound on the sum.

### First-order lifts and transport

- [x] Construct compatible roots and identify [the integral kernel](Curvy/PrimeOrders/ThetaKernel.lean). Prove the [first-order quotient](Curvy/PrimeOrders/DualLift.lean) is a dual number ring and recover the [coefficient laws](Curvy/PrimeOrders/BracketLaws.lean) over the completion.
- [x] Characterize the [column image](Curvy/PrimeOrders/ColumnImage.lean) in both directions. Prove the [isolated maximum](Curvy/PrimeOrders/SharpReadings.lean) and the [real-radius supremum](Curvy/PrimeOrders/RealReadings.lean).
- [x] Prove the leading term survives the [unit factors](Curvy/PrimeOrders/ExactFlag.lean) when $p\nmid m$. Obtain the [exact envelope](Curvy/PrimeOrders/MeasuredPeak.lean) at every measured mark with the prescribed chart conditions.
- [x] Realize nonnegative rational base weights and [transport the input by Frobenius](Curvy/PrimeOrders/FrobeniusSlots.lean). Derive the [first upper bound](Curvy/PrimeOrders/SharedReadings.lean) for $x\le c$ and the [second at zero weight](Curvy/PrimeOrders/DoubleReading.lean). The shared inequalities allow a zero derivative.
- [x] Test the two lifts, independent maxima and common kernels in [exact quadratic examples](scripts/check_lifts.py). Audit the [theorem types and dependencies](scripts/audit_lifts.lean).

### Remaining estimates in dependency order

1. **Supply the chart data.** At primes of D derive the local flags, contact bounds and first coefficients from the fibre equations. Treat the wild branches at 2 and 3 on both covers. Produce a controlled change of basis and a single mark for the entire frequency range. Test the dyadic half-depth hypothesis on those marks.
2. **Integrate the shared estimates.** Restrict successive higher readings to the common kernels, including the third slot at 2 on D. Justify passage from rational weights to the actual shared measurements, track the slot weights and prove the local rates in §§5–6 of the [manuscript](docs/prime-orders.md#source-and-scope). The continuity proof for isolated suprema alone does not establish this step.
3. **Global comparison.** Derive the mean height, archimedean bounds and spectral inequality with their constants. Construct `Measurements` from [Height.lean](Curvy/PrimeOrders/Height.lean). For the strengthened comparison prove `LocalX.Upper` in [Integrated.lean](Curvy/PrimeOrders/Integrated.lean). That estimate now implies `Rated` for a 3-full triple. For the total bound alone the sparse range $P(N)^8<N$ suffices. The pair bounds require their own full domain.
4. **Power exclusions.** Check `Bounded` by a kernel-verifiable certificate or a proof and discharge `TwoCubes` independently. A successful executable search cannot supply a Lean proof term. The [toolchain comparison](docs/prime-orders.md#source-and-scope) records why the external proof is separate.

## 7. Match integer outputs across primes

The [proof guide](docs/integer-jets.md) works through $1+5=6$ and the count of large gaps. All primes use the same normalized integer at a given site. The underlying Witt witnesses are local.

- [x] Prove the [joint content formula](Curvy/Jet/Content.lean) with its exceptional factor, then identify it with an [integer gcd](Curvy/Jet/Integer.lean).
- [x] Determine the exact [balanced column image](Curvy/Jet/Balanced.lean). Use the arithmetic derivative to represent the integer class modulo the site.
- [x] Impose exact addition and determine the [determinant class](Curvy/Jet/Spectrum.lean). Keep that class while attaining every support maximum by [a common shift](Curvy/Jet/Sharp.lean).
- [x] Bound the [mean logarithmic derivative](Curvy/Jet/Mean.lean). Prove [many jumps modulo one](Curvy/Jet/Oscillation.lean) and the resulting [two-sided gap obstruction](Curvy/Jet/Gap.lean).
- [x] Detect the class using [one further digit](Curvy/Jet/Trace.lean) in the mixed determinant, then recover the original reuse test by averaging.
- [ ] Test whether the arithmetic chart and the common kernels in stage 6 require a common integer output. Derive the allowed output space from the inputs before pricing it. If rational denominators are allowed, track their archimedean cost and local precision explicitly.
- [ ] Determine which output classes survive restrictions on the **same** Witt input at two successive slots. The one-slot integer calculation leaves that question open.

## 8. Frobenius on prime circles

The [general construction](docs/frobenius-circles.md) and
[arithmetic examples](docs/cubic-twisted-trace.md) have separate axiom
reports for [the operators](scripts/audit_frobenius.lean) and
[the arithmetic applications](scripts/audit_cubic_twist.lean).

- [x] Use one group representation and choose an optional Frobenius representative at each prime. Prove invariance under changes of representative. Distinguish an omitted factor from a vanishing first character.
- [x] Lift the two-label chain map and the finite average. Recover the same trace on each repetition. Prove absolute summability of the weighted packets for $\Re s>1$.
- [x] Tensor the residue transfers with the representation and its dual. Prove the two refinement squares, reduce the determinants at every depth, and sum the powers to their logarithmic derivatives.
- [x] Prove local uniform convergence and nonvanishing of the exterior products for finite groups. Identify the sums of all returns with the [logarithmic derivatives of both products](Curvy/Frobenius/Global.lean).
- [x] Construct the complex of entire pairs with specified archimedean factors. Recover the scalar complex and its global trace. Identify both exterior products and the signed logarithmic derivatives for Dirichlet characters.
- [x] Recover a rank-two Euler polynomial from two traces. Verify the $S_3$ transposition and three-cycle patterns for all powers. Check the two small-prime factor patterns independently.
- [x] Compute the [label kernel and cokernel](Curvy/Frobenius/LabelCohomology.lean) and the induced powers. Sum the [cubic cohomological traces](Curvy/Cubic/Cohomology.lean) to obtain the logarithmic derivative on the right half-plane.
- [x] Derive [arithmetic Frobenius](Curvy/Cubic/Places.lean) on the integral roots of $x^3-4x+1$. Prove independence of the class away from 229 and the transposition and three-cycle laws at 2 and 3. At 229 prove [decomposition equals inertia](Curvy/Cubic/Inertia.lean) and compute the [fixed line](Curvy/Cubic/FixedLine.lean). Restore its factor in the [packet and exterior calculations](Curvy/Cubic/Returns.lean).
- [x] Solve the [twisted complex](Curvy/Twisted/Complex.lean) for a nonprincipal primitive Dirichlet character and specialize to a nonreal character of conductor 5. Prove the [finite trace formula](Curvy/Twisted/Trace.lean) with dual returns, gamma and conductor terms, and both horizontal integrals. Verify an [explicit nonzero trace](Curvy/Twisted/Witness.lean) at a simple trivial zero of the ordinary L-function and its disappearance under completion.

### Next checks

1. **Pass to infinite height.** Prove zero-count and horizontal logarithmic-derivative estimates for the completed quartic pair. Choose clear heights tending to infinity, control the tails for a stated test class and pass the finite identity to the limit. A clear contour alone gives no bound on the integrals.
2. **Continue the cubic product (written checkpoint).** The [ideal-class bridge](docs/cubic-class-field.md) identifies the corrected Euler product with the zeta quotient and a nontrivial unramified Hecke character of $\mathbb Q(\sqrt{229})$, whose class group has order three. Classical Hecke continuation gives the entire symmetric completion $229^{s/2}\Gamma_{\mathbb R}(s)^2A(s)$. A written graph/graded-trace argument gives a genuine completed nonzero finite trace, not a located zero. Formalize the arithmetic and analytic dependencies (or expose them as explicit hypotheses), generalize the exterior-pair interface and instantiate it. The 669-prime independent norm-equation control is executable but is not a Lean proof.
3. **Compare decompositions.** The $S_3$ regular representation gives the [four local denominator identities and global order comparisons](docs/cubic-class-field.md#3-continuation-completion-and-multiplicities), including inertia at 229. See steps 7 and 9 for the conditional order transfer and the proved finite decomposition. Keep the scalar zero count, global cohomology comparison and open positivity estimate separate.

4. **Concrete class number (Lean proof).** The [class-number computation](docs/class-number-229.md) completes the integral-basis, degree, signature, discriminant, and exhaustive small-ideal obligations. The [new theorem](Curvy/Cubic/ClassNumber229.lean) is an unconditional `NumberField.classNumber Field229 = 3`; the explicit generator has order three. All three modules are reachable from the root and have a dedicated axiom audit. This removes reliance on a class-number table or an unramified cubic for this arithmetic step. Next, formalize the reciprocity identification and analytic dependencies separately; the completed Hecke pair remains a distinct target.

5. **Concrete class character (Lean checkpoint).** [ClassCharacter229](Curvy/Cubic/ClassCharacter229.lean) constructs the faithful nontrivial character of the actual class group, gives the split ideal classes at 3 and 5, proves the norm-four inert prime at 2 and principal unique ramified prime at 229, and checks the character-line basis change for the standard representation. [The comparison](docs/cubic-class-character.md) gives all four class-side denominators, unconditional actual factors at 2, 3 and 229, finite product identities and a conditional all-prime product transfer from explicit arithmetic conjugacy agreement. The all-prime Artin reciprocity assignment, Hecke completion/exterior-pair layer trace and infinite-height transfer are still distinct obligations.

6. **Completed cubic exterior complex (conditional Lean checkpoint).** [HeckeCompletion](Curvy/Cubic/HeckeCompletion.lean) uses the actual rank-two plus ramified-line factors, proves self-dual Euler polynomials and exact level independence, and defines the entire-pair complex directly by the two exterior products. Given explicit entire continuation, right agreement and reflection, the graph, kernel, image, graded finite trace, full four-sided packet contour and vanishing on boundaries are proved with conductor 229 and two real gamma factors. Conversely a normalized entire pair would supply the analytic bridge, not its existence. The [independent-spectrum obstruction](docs/cubic-hecke-completion.md#independent-global-spectrum-an-obstruction-and-a-testable-target) proves finite arithmetic denominator products have no zeros in the positive half-plane. Continue the arithmetic reciprocity and analytic-order transfers, quantitative infinite-height bounds, then a genuinely independent global comparison construction; do not infer RH/GRH or positivity.

7. **Shared multiplicity comparison (conditional Lean checkpoint).** [OrderTransfer](Curvy/Cubic/OrderTransfer.lean) eliminates the exterior factor before continuation. Given four nonzero entire symbols and the two exterior identities, it proves the shared-order relation and weighted finite trace comparison. A Hecke completion additionally gives the individual cubic and regular orders and graded comparison at arbitrary refinements. [Scope and controls](docs/cubic-order-transfer.md) distinguish these results from the open arithmetic instantiation and quantitative infinite-height bounds.

8. **Residue comparison and split reciprocity (Lean).** [ResidueBridge](Curvy/Cubic/ResidueBridge.lean) proves the inert case for arbitrary primes, identifies the quadratic root ideals and their norm and principality tests, and reduces all-prime conjugacy agreement for the actual residue assignment to [one split-prime equivalence](docs/cubic-residue-bridge.md). Prove the remaining equivalence between norm representation and a cubic root for split good primes. The independent control through 50,000 is finite. The regular representation and quantitative contour work can proceed independently of this missing reciprocity theorem.

9. **Regular action and determinant product (Lean).** [Regular](Curvy/Cubic/Regular.lean) constructs one simultaneous intertwiner for all six permutations, identifies the full inertia-fixed space at 229, and proves the [regular Euler product](docs/cubic-regular.md) on the right half-plane. The Dedekind prime-ideal comparison and completed sign factor remain to be formalized. See step 10 for the contour estimates.

10. **Infinite-height cubic trace (conditional Lean checkpoint).** [HeightTrace](Curvy/Cubic/HeightTrace.lean) derives zero counts, safe horizontal heights, vertical integrability and absolute graded-trace convergence for complex smooth compactly supported time tests. The [two-sided trace identity](docs/cubic-height-trace.md) requires a Hecke completion and an eventual global size bound. Prove or supply these inputs separately. See step 11 for the bounded comparison test.

11. **Independent inverse limit (negative verdict for this candidate).** [LocalLimit](Curvy/Cubic/LocalLimit.lean) identifies the algebraic spectrum of compatible finite determinant quotients. No new spectral point appears. Forward Frobenius and class-character systems cannot surject equivariantly onto a nontrivial completed target, and adjoining reflected factors still misses every open-strip jet. The [controls and decision](docs/cubic-local-limit.md) separate this obstruction from the finite-prime result and from the open problem of other global spaces. Review the arithmetic inputs or specify a new global domain before another construction.

12. **Compare the arithmetic tensor curve (source audit).** The [pinned import study](research/tensor-audit/) separates two routes to an RH statement and traces the Hecke solution to a scalar calibration using Artin data. The [scalar audit](research/tensor-audit/calibration.md) isolates the remaining value at zero and proves its invariance under a compatible refinement. The discrete return criterion is conditional. The [compiled recurrence and mode slice](research/tensor-audit/spectral-slice.md) checks actual upstream dependencies and proves conditional positive-support agreement and exclusion of an origin offset. The [compiled Artin comparison](research/tensor-audit/artin-comparison.md) specializes the actual inertia average, tame charge and real shifts to the discriminant-229 arithmetic interface, and conditionally recovers every ramified return using the upstream uniqueness instance. The [compiled tower calibration](research/tensor-audit/tower-calibration.md) identifies the three required interfaces, shows the level spectrum is supplied by height transfer and the modes theorem, and conditionally transports tests and normalized singleton frequency masses for compatible Artin characters inside the upstream tower. The [compiled modes and wave audit](research/tensor-audit/modes-wave.md) uses the actual closures, proves omitted-label invariance and conditional energy uniqueness, and shows that an ordinary fixed probability law on S3 cannot encode the rank-two ramified Artin return at the sixth power; with the full comparison the ramified prime must be omitted from the raw model. The [compiled arithmetic tilt audit](research/tensor-audit/tilt-convolution.md) replays canonical specialization and tilt convolution; the proof uses a full category with ordinary tensor convolution and an infinite coprime road, which cannot be supplied by repeating a finite set of places. The three-law call-payoff error and bounded-strike nonidentifiability are checked without claiming a Curvy arithmetic realization. The [height-anchor audit](research/tensor-audit/height-anchor.md) replays actual TransferHeight, KernelAlignment and StageTransfer: normalized whole-slot price agreement, affine cancellation and quadratic scaling transfer energy at all admissible widths, with stage/source/recovery/energization and rank/row inputs still explicit. Finite comparisons lose a factor under inverse scaling and do not supply the whole-profile anchor. The [rank/row and aligned-stage checkpoint](research/tensor-audit/rank-row-stage.md) completes the full actual rank/row gate: 23 axiom reports, 14 kernel replays and seven compiled dependency paths. The [compiled aligned-stage input slice](research/tensor-audit/aligned-inputs.md) now compiles and replays source translation, all-width wire closure, reversed places and motion, reversal existence, recovery, kernel, `RichClosure.epochTheoryPlus`, and `Packet.EnergizationClosure.energization`: 1,477 pinned source blobs, 234 externals, nine exact replays and only the three standard Lean axioms. `TransferProof.aligned_stage` and `HaveTapeTransfer.ClosureTransfer` remain source-inspected; this still does not establish the full aligned transfer or an independent global spectrum. The all-prime class-field and independent spectral existence gaps remain. Keep external proof verification separate from the [Guinand–Weil manuscript](papers/guinand-weil/) and its finite windows.

## What would count as a new inequality?

For **abc**, prove an independent uniform estimate $M/(ab)\le C_\varepsilon D^\varepsilon$ with $D=\operatorname{rad}(abc)$ and $M=abc/D$. Recovering $M$ from the supplied $N$ yields the identity $M/(ab)=c/D$. The estimate requires a further argument. Stage 7 shows that imposing one global integer for each normalized first-order reading can make the desired bound false, even though every local peak remains attainable.

For **RH**, the [one-step energy criterion](Curvy/WindowEnergy.lean) needs an upper bound on every whole height window. The [signed Möbius criterion](docs/return-growth.md) needs a root limsup at most one, down from the proved $\sqrt{1.07}$. The [one-sided criterion](docs/prime-window.md) gives a third sufficient condition. Any of the three estimates would suffice. Separating positive forms on the [full quotient](Curvy/PositiveForms.lean) would also require simplicity. Keep claims about these estimates separate from the completion of the comparison library.

## Separate prime-gas and spectral integration tranche

The [implementation roadmap](docs/research-integration-plan.md) and [live checkpoint](docs/research-integration-checkpoint.md) track the bounded follow-up to the compatibility controls: compound-Poisson coefficients, constructive local-to-global gluing, adelic signed trace alignment, finite-field positive control, reproducible spectral-triple experiments, and extraction of reusable ERH lemmas. This does not replace the release review or advance an unresolved claim. See the [initial exact finite control](docs/prime-gas-dirichlet.md).

The [bounded research synthesis](docs/research-integration-synthesis.md) maps G1–G6 claims to their checked or numerical evidence and records terminal mathematical boundaries. Its final candidate verification is tracked separately in the checkpoint; the PR remains draft-only.

**Aligned-stage audit supersession (1 January 2027).** The current [compiled aligned-stage closure](research/tensor-audit/aligned-inputs.md) supersedes the earlier partial-slice wording above: `TransferProof.aligned_stage` now compiles and replays with the preceding closures (ten roots, 1,497 pinned source blobs, 234 external names, and only the three standard Lean axioms). `HaveTapeTransfer.ClosureTransfer`, the Curvy arithmetic identification, all-prime reciprocity, and independent global spectral existence remain open.

**Transfer closure update (1 January 2027).** The same audit now includes `HaveTapeTransfer.proved`: eleven roots, 1,498 pinned source blobs, 234 external names, and eleven exact replays. The transfer closure depends on the verified aligned stage and still does not provide the Curvy arithmetic identification or an independent global spectrum.

**Height-transfer update (1 January 2027).** `Tape.Label.Phase.Height` now compiles and replays `transfer_height_aligned` and `transfer_height` in the same pinned environment: twelve roots, 1,515 pinned source blobs, and only the standard Lean axioms. This verifies the formal height-transfer interface, not a Curvy arithmetic identification or global spectral realization.

**Modes-closure update (1 January 2027).** `ModesClosure.modesTheory` now compiles and replays in the pinned environment: thirteen roots, 1,694 pinned source blobs, and 314 external names. It proves ModesTheory using signedTheory and resolverTheory internally. Its spectrum method needs spectral energy, supplied by transfer given a phase conferring the required laws. This is not an independent global-spectrum construction and does not imply RH/GRH or positivity.

**Trivial-mode multiplicities (1 January 2027).** The [phase and zeta audit](research/tensor-audit/phase-zeta-mass.md) derives exact line multiplicities and finite weighted sums from a compatible phase, using the upstream analytic comparison. Next trace the construction of a full tape witness before invoking IsLevel. Keep the contribution of any remaining strip zeros explicit when comparing with the four windows. The nontrivial discriminant-229 mode requires its own coefficient and completion comparison.

**Full Artin tapes (2 January 2027).** The [witness audit](research/tensor-audit/artin-tape.md) traces how reversal produces fullness and local Artin labels from a valid emitter. Under the spindle closing conditions and Frobenius horizon, a single narrowed tape works for all finite Galois labels. Next check the closing construction that supplies emitter validity and clustering. The existence of those data for Curvy and the independent ramified comparison at 229 remain open.

**Emitter construction (2 January 2027).** The [closure audit](research/tensor-audit/emitter-closing.md) checks the upstream construction with pricing, archimedean pricing and aperture as inputs. Exact transport makes one evaluation above mass per box and subset sufficient to test field refinement. The spindle already supplies compatible profile slots. Trace that node law back through assembly and audit the three remaining theories before treating the witness as independently constructed.

**Field transfer (2 January 2027).** The [static assembly audit](research/tensor-audit/field-transfer.md) derives neutral bundles of every positive rank from rooted hubs at integer widths. For two fields under the stated slot and strip bounds, exact compatibility at the limit is equivalent to vanishing rank distance for each fixed profile. Full assembly still assumes exact laws for the roots and their children. Next check how the offer supplies these systems, beginning with `Mixed.Load` and the child synchronization argument.

**Paired levels (2 January 2027).** The [root and spectrum audit](research/tensor-audit/rooted-offer.md) separates the supplies used for the width upgrade and the multiplier-one roots. Given a full machine and the indicated pricing and base interfaces, one paired level suffices for the mode spectrum statement on every subfield of that level. No analytic zero identification follows. Next trace `Preliminary.billing` through `existsWireLaw`, checking the source of the energy cap and the use of horizon Frobenius before applying the modes theorem.

**Interval energy and prime distribution (2 January 2027).** The [billing audit](research/tensor-audit/wire-energy.md) gives a uniform bound for each fixed step test under common strip bounds and billing. The translated prime limit is unchanged by any finite set of edits, including deletion of 229. The compiled path to Chebotarev uses Weil's explicit formula. The [review draft](papers/guinand-weil/README.md) now compares its hypotheses and signs. Next check how `EpochClosure` constructs the indiscernible stage and normalized prices used by `Packet.EnergizationClosure`.

**Epoch prices and comparison maps (2 January 2027).** The [stage audit](research/tensor-audit/epoch-prices.md) uses the concrete epoch and certification proofs. Given a valid motion, its horizon law and good arithmetic wires at all levels in the ambient setting, corrected heights equal the Jordan triangle intercept or its relaxation on general profiles. A discrepancy on one fitting profile excludes an equivariant length-preserving map carrying all slots between certified stages over the same group. The mixed-rank comparison alone supplies no such map. Next trace the compiled energy and modes inputs of `First.PriceClosureEarly`.

**Finite spectral samples from one arithmetic height (2 January 2027).** The [paired-level audit](research/tensor-audit/early-spectrum.md) retains the billing witness in the early spectrum argument. With a regular base whose arithmetic structure is full, a medium machine and one positive paired level, the same normalized step height bounds supported Fourier samples and, separately, scalar samples weighted by critical-line zeta orders. The bounds overlap. They give no transfer of the signed finite-window error or completeness of a zero list. Next check how `First.RealizationEarly.early_induction` obtains the pairing from `OfferAPI.plan` and `HaveBase.valid`, then isolate the actual construction behind each input.
