# Completing Curvy

**First release goal.** A reader can build the pinned project, find the exact Lean statement behind each headline result, reproduce the controls and identify every assumption still needed. The current comparison results are substantial enough to review now. An independent proof of abc or RH is outside the release criteria.

**Research goal.** Construct a coefficient system in which one operation recovers the existing spectral trace and another detects exact additive compatibility. The central test is whether the relative positions of the two returns survive passage from finite residue labels to global sections.

**Next Lean task.** Prove the mixed coefficient identity in the [joint determinant experiment](docs/joint-determinant.md). It has a small exact test, a specific failure case and no analytic prerequisites.

## Work order

| Priority | Deliverable | Dependencies | Completion test |
| --- | --- | --- | --- |
| 0 | Review and release the verified comparison library | Current research branch | A clean checkout reproduces the release record and each major claim has a reviewed proof or scope note. |
| 1 | Joint determinant of two marked returns | Existing finite matrices | Both axes recover the original factors. The mixed coefficient recovers the companion test. |
| 2 | Compatible reduction and arithmetic support | Existing additive quotient, then 1 for the determinant comparison | The same marked observation survives changes of resolution with a proved normalization. |
| 3A | Six distinct labels at independent levels | Existing companion optimizer | A uniform estimate or a counterfamily for the precise minimum below. |
| 3B | Zero counting and real-place normalization | Existing contour and exterior modules | Remove the outstanding counting hypothesis and distinguish the specified Gaussian from its verified alternative. |
| 4 | Global marked coefficients | 1 and 2, plus the real-place work for an intrinsic construction | A single construction passes both comparisons, with justified support and limits. |

Begin 0 and 1 together. The two tasks under 3 can proceed independently. Neither the six-label bound nor a sharper zero count is a prerequisite for trying a finite-support construction in 4.

## 0. Finish the first release

The [research snapshot at 449efa4](https://github.com/LadyElinor/Curvy/tree/449efa40405133900b1bcc0f59d69bed5cdd384a) is the starting point for [draft PR #1](https://github.com/LadyElinor/Curvy/pull/1). Its recorded audit covered 2,921 declarations in 139 component modules and the root. These counts describe that revision only.

Review the draft in four passes. For each pass check that the public claim follows from the cited hypotheses, including the signs, multiplicities and scope of any limiting argument.

| Review area | Established in the branch | Boundary to preserve |
| --- | --- | --- |
| [Prime circles](Curvy.lean), [packets](docs/primitive-packet-trace.md) and [radical towers](docs/independent-radical-towers.md) | Frequency mismatch, forward coefficients and obstructions for specific transverse models | The full arithmetic space and its support functor still require a construction. See the [formalization boundary](docs/cohomology-verification.md). |
| [Contour comparison](docs/contour-comparison.md) and [exterior complex](docs/exterior-complex.md) | The explicit formula, theta quotient, algebraic spectral multiplicities and graded trace | The Gaussian is supplied. A Hilbert completion and trace-class evolution have separate proof obligations. |
| [Companions](docs/companions.md) and [four sums](docs/companion-gluing.md) | Exact addition, primitive determinant spectrum, common shifts and finite optimization | Controlling the first coordinate leaves the minimum relative gap $c/D$ unchanged. |
| [Return classes](docs/return-classes.md) and [energy](docs/arithmetic-relations.md) | The mixed trace detects reuse. Reflection gives a lower bound on energy. | The two separate determinants forget the marks. The matching energy upper bound is RH-equivalent. |

### Release checklist

- [ ] Record a candidate commit and the pinned [Lean](lean-toolchain) and [Mathlib](lake-manifest.json) revisions. Build it from a clean checkout and retain the command log.
- [ ] Run the ordinary suite on changes and the full replay for the candidate. Automate these checks or attach the corresponding logs to the release review.
- [ ] Verify that every component is reachable, all topic reports pass, optimized Python refuses the controls and the [axiom audit](scripts/audit_all.lean) accepts only the three listed axioms. Keep the [external RH comparison](docs/rh-bridge.md#verification-across-versions) separate.
- [ ] Resolve review findings, sync the README and PR description with the tested commit, then review for merge. Tag the reviewed tree only after checking what reached the default branch.

~~~sh
lake exe cache get
python3 scripts/verify.py --replay
~~~

The [runner](scripts/verify.py) includes the ordinary suite, replays each component separately and replays the root from its imports. For each new proof, import it through the root, add the appropriate theorem report and register any new control in the runner.

## 1. Retain the mixed coefficient

[no_recovery](Curvy/ReturnClasses/Pencils.lean) rules out recovering the cross-trace from the two separate determinant functions. Keep both operators in one determinant before specializing either variable.

- [ ] Add a module named JointDeterminant under [ReturnClasses](Curvy/ReturnClasses). For unweighted marked returns $R_u=\sqrt p\,T_u$, define $F=\det(I-XR_u-YR_v^{\mathsf T})$. Prove that the axes give $1-X$ and $1-Y$.
- [ ] Prove $1-[XY]F=p\,\operatorname{tr}(T_uT_v^{\mathsf T})$. Recover [scored_determinant](Curvy/ReturnClasses/Arithmetic.lean) and [mixed_gluing](Curvy/ReturnClasses/Pencils.lean) by extracting each local coefficient before multiplying.
- [ ] Check coincident and unequal marks, trivial depth and simultaneous relabeling. Require the product of the separate determinants to fail the coincident-mark test. Preserve the exact [eight-row example](docs/joint-determinant.md#exact-small-cases).

**Stop condition.** Even a correct finite polynomial need not give an Euler product. At residual depth zero the [simultaneous substitution](docs/joint-determinant.md#a-limit-on-globalizing-the-experiment) tends to zero in the open strip. Start with finite marked support.

## 2. Explain resolution and support

There are two different choices to justify.

1. **Resolution.** Construct reduction maps between successive [additive complexes](Curvy/ReturnClasses/Complex.lean) and their degree-one quotients. For $B_d(u,v)=\operatorname{tr}(T_uT_v^{\mathsf T})$ at raw depth $d+1$, prove the proposed consistency test below and its iterated version. A match at depth $d$ should have exactly one matching lift among the $p$ choices for the second mark.

   $$
   B_d(u,v)=\frac1p\sum_{j=0}^{p-1}B_{d+1}(u,v+jp^d).
   $$

2. **Arithmetic depth.** Starting from $N=abc$ and $A_k=\mathbb Z/p^k\mathbb Z$, test the quotient $A_k/NA_k$. Prove its order is $p^{\min(k,v_p(N))}$, transport the marks and dilation, and show stabilization. Give a trivial quotient at an absent prime the neutral factor. For $p\mid N$, recover the current raw depth and one fewer layer in cohomology. State explicitly that $N$ is still supplied.

**Pass condition.** Recover the radical, residual multiplicity and reuse predicate for the same triple after refinement. Check $1+8=9$ at marks $(8,20)$ and $(8,9)$, which must give 12 and 0. For diagrams distinguish the product over incidences from the radical over distinct primes. Respect the [noncommuting projection](Curvy/ReturnClasses/Projection.lean) by treating forward inclusion and reverse averaging separately.

## 3A. Resolve the unrestricted six-label question

For a [chain](Curvy/Companions/Chain.lean) with six pairwise distinct values $a,b,d,c=a+b,e=b+d,f=a+b+d$, set $\Delta=\operatorname{rad}(abcdef)$. Let $g(q)$ minimize $z/d-x/a$ over positive, primitive, compatible assignments at independently chosen positive levels. Decide whether

$$
\forall\varepsilon>0\ \exists C_\varepsilon>0\ \forall q,\qquad
g(q)\le C_\varepsilon\Delta(q)^\varepsilon.
$$

- [ ] Define the minimum using [bounded_optimum](Curvy/Companions/Search.lean) and prove that the optimal integer score divided by $abd$ gives $g(q)$. Use [levels_iff](Curvy/Companions/Completion.lean) to check both congruence and parity.
- [ ] Formalize the [six-label benchmark](docs/companion-gluing.md#a-six-label-benchmark-for-the-roadmap) $g(1,63,17)=120/17$. Extend the [existing exhaustive checks](scripts/check_gluing.py) to track optimal gaps against $\Delta$ at increasing cutoffs. Retain the exact inputs, levels and witness for each record. Keep $(1,31,3)$ at $2/3$ and the repeated-label case $(1,31,1)$ at $16$ as controls.
- [ ] Prove a uniform upper estimate or give one fixed positive exponent and a family on which the ratio is unbounded **after minimization**. A bound on comparable levels, an endpoint congruence without a middle lift, or a finite search leaves this question open.

## 3B. Complete the spectral benchmarks

Follow the [spectral plan](docs/spectral-roadmap.md) for the analytic details.

- [ ] Prove [offOrdinateBound](Curvy/CountingLaw.lean) at every sufficiently large height missing the zeros. Reuse the existing right-limit argument to obtain the inclusive $O(\log T)$ error with multiplicity. The [Jensen upper bound](Curvy/JensenCount.lean) alone allows much larger errors.
- [ ] Derive a real-place condition from the proposed dynamics, prove it selects the normalized Gaussian and recover its Mellin factor. Test it against [extra_point](Curvy/ExteriorControl.lean), which preserves the central phase but adds a spectral point at 2. If the Gaussian equation is simply postulated, record conditional uniqueness only.

## 4. Test one global construction

Start with two primes and two relations sharing a label. Specify the common basis, cochain maps, differential, support and trace before comparing with target values. Show that changing a shared label changes both restrictions coherently. A direct sum with unrelated marks would leave this unexplained.

Advance to a global claim only when the same construction passes all three tests.

- **Arithmetic.** The finite restriction gives the four-face test, including the [repeated-label lower bound](Curvy/ReturnClasses/Repeated.lean). Prove where the marks and depth rule come from.
- **Spectral.** Forgetting the marks recovers the [exterior quotient](Curvy/ExteriorCohomology.lean) and [signed trace](Curvy/ExteriorTrace.lean), including both boundary terms, the real place and analytic orders. Test asymmetric smooth compact inputs and the blank prime window around $\log 6$.
- **Limits.** Specify admissible refinements and prove the result is independent of their order. Use [arbitrary exhaustion](Curvy/SectorCutoffs.lean) as a rejection test. If this fails, give two admissible refinements with incompatible answers and state exactly which model they exclude.

## What would count as a new inequality?

For **abc**, prove an independent uniform estimate $M/(ab)\le C_\varepsilon D^\varepsilon$ with $D=\operatorname{rad}(abc)$ and $M=abc/D$. Recovering $M$ from the chosen depths yields the identity $M/(ab)=c/D$. The estimate requires a further argument.

For **RH**, the [one-step energy criterion](Curvy/WindowEnergy.lean) needs an upper bound on every whole height window. The [signed Möbius criterion](docs/return-growth.md) needs a root limsup at most one, down from the proved $\sqrt{1.07}$. Either estimate would suffice. Separating positive forms on the [full quotient](Curvy/PositiveForms.lean) would also require simplicity. Keep claims about these estimates separate from the completion of the comparison library.
