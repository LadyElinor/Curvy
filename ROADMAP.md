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

**Next Lean task.** Bound the change in the LCM product between adjacent grid cells and separate the deterministic main term from the signed error. Use the exact factorial split as a control. Retain the independent problem of constructing the global source of the marks.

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
| 5 · open | Arithmetic lower estimate | Factorial split and uniform rounding | Produce passing windows for every positive allowance beyond every threshold. |

Continue the release review alongside research. Keep the two comparisons in stage 4 separate from any claim that their common inputs arise intrinsically.

## 0. Finish the first release

The [verification record](docs/verification.md) identifies the tested source tree and the exact checks on [draft PR #1](https://github.com/LadyElinor/Curvy/pull/1). Review and release decisions remain separate from technical verification.

Review the draft in five passes. For each pass check that the public claim follows from the cited hypotheses, including the signs, multiplicities and scope of any limiting argument.

| Review area | Established in the branch | Boundary to preserve |
| --- | --- | --- |
| [Prime circles](Curvy.lean), [packets](docs/primitive-packet-trace.md) and [radical towers](docs/independent-radical-towers.md) | Frequency mismatch, forward coefficients and obstructions for specific transverse models | The full arithmetic space and its support functor still require a construction. See the [formalization boundary](docs/cohomology-verification.md). |
| [Contour comparison](docs/contour-comparison.md) and [exterior complex](docs/exterior-complex.md) | The explicit formula, theta quotient, algebraic spectral multiplicities and graded trace | The local rotation symmetry is supplied. A Hilbert completion and trace-class evolution have separate proof obligations. |
| [Companions](docs/companions.md) and [four sums](docs/companion-gluing.md) | Exact addition, primitive determinant spectrum, common shifts, finite optimization and the [six-label obstruction](docs/six-label-gap.md) | Controlling the first coordinate leaves the minimum relative gap $c/D$ unchanged. |
| [Return classes](docs/return-classes.md) and [energy](docs/arithmetic-relations.md) | The joint determinant detects reuse. Its extracted product stabilizes for fixed arithmetic data. Reflection gives a lower bound on energy. | The two separate determinants forget the marks. The matching energy upper bound is RH-equivalent. |
| [Prime windows](docs/prime-window.md) | The arithmetic premise implies RH. A finite grid per window suffices after quantifying over allowances and thresholds. | The existence of such windows is open here. The proof covers zeta alone. |

### Release checklist

- [x] Record a candidate commit and the pinned [Lean](lean-toolchain) and [Mathlib](lake-manifest.json) revisions. Build it from a clean checkout and retain the command log.
- [x] Run the ordinary suite on changes and the full replay for the candidate. Automate these checks or attach the corresponding logs to the release review.
- [x] Verify that every component is reachable, all topic reports pass, optimized Python refuses the controls and the [axiom audit](scripts/audit_all.lean) accepts only the three listed axioms. Keep the [external RH comparison](docs/rh-bridge.md#verification-across-versions) separate.
- [ ] Complete the five review passes, resolve any findings and make a merge decision. Recheck the README and PR description at the final head. Tag the reviewed tree only after checking what reached the default branch.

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

Keep $m$ fixed across the window. Write $L(n)=\operatorname{lcm}(1,\dots,n)$, $J(n)=L(n)/L(n-1)$ and $P_m(N)=\prod_{j=1}^m L(\lfloor N/j\rfloor)$.

1. Prove $P_m(N+1)=P_m(N)\prod_{j\mid N+1,\ j\le m}J((N+1)/j)$. Check $m=0$, $m>N$ and a change at a perfect power. Use the complementary product for $j>m$ to check the factorial recurrence.
2. Separate the smooth part of $\log P_m(N)$ from $\sum_{j=1}^m(\psi(N/j)-N/j)$. Quantify the factorial, harmonic-number and endpoint errors at the actual sample $x_N=\max(Y,N/m)$. Check that the errors fit inside the allowance uniformly in the window.
3. Seek a lower estimate on this signed sum across the entire grid. Require an argument independent of RH, `Upper`, the matching energy bound or any equivalent input. If the estimate fails for a proposed model, record the precise hypothesis that fails.

An arbitrary nonzero integer determinant divisible by the prescribed product has absolute value at least that product. The diagonal experiment attains equality for every mark. Any new estimate based on matrices needs an independent bound on their ordinary size. The arithmetic grid and the global coefficient problem in stage 4 can be investigated independently.

## What would count as a new inequality?

For **abc**, prove an independent uniform estimate $M/(ab)\le C_\varepsilon D^\varepsilon$ with $D=\operatorname{rad}(abc)$ and $M=abc/D$. Recovering $M$ from the supplied $N$ yields the identity $M/(ab)=c/D$. The estimate requires a further argument.

For **RH**, the [one-step energy criterion](Curvy/WindowEnergy.lean) needs an upper bound on every whole height window. The [signed Möbius criterion](docs/return-growth.md) needs a root limsup at most one, down from the proved $\sqrt{1.07}$. The [one-sided criterion](docs/prime-window.md) gives a third sufficient condition. Any of the three estimates would suffice. Separating positive forms on the [full quotient](Curvy/PositiveForms.lean) would also require simplicity. Keep claims about these estimates separate from the completion of the comparison library.
