# Arithmetic tensor geometry and BSD: research checkpoint

Status: independent elementary controls; upstream full proof audit **not complete**.
This branch starts from Curvy main at 213a7406d61bbf7e7caa22ab3bf8928842b76cf2, not the existing trace-control PR. Do not merge or import an external rank or Riemann-hypothesis claim on the basis of this record.

## Pinned primary sources

All openai/math sources inspected at revision [25d68c071b4859f800ddbe07a3d51f37830104d2](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2).

- [Arithmetic tensor geometry, Dec 11 directory](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026); source blob 0a77d073455e0aad605714aed0fc009598b633a6. Introduction and statements of planar two-error theorem, per-copy bound, robust cut-rank theorem and transfers at archimedean and finite places examined, not entire proof.
- [Simultaneous adelic comparison, Dec 14](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026); source blob 440a38e44279db31aef0cc1d03dd94debf1e7a81. Introduction, simultaneous comparison, window rules and polynomial window increment statements examined.
- [BSD family scope](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/docs/386.md) and [rank manuscript](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/On-the-Birch-and-Swinnerton-Dyer-Conjecture-for-elliptic-curves-over-Q-December-19-2026).
- [History](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/history.md) distinguishes rank equality from the general leading-coefficient formula. The latter is not the target here.

## What the tensor geometry claims, and limits

1. For placed diagonal tensors D_I(d) (one index shared at sites I), spectral cost is half-perimeter of the convex hull times log d. Costs add for independent tensor products. This is extremely close in geometric form to Curvy's three-site cost on logarithmic coordinates; however, equality of cost functions is not an implication about ABC, elliptic curves, or prime-circle spectra. The mathematical objects and admissible maps differ.
2. The Dec 11 two-error bound requires the target to be a product of shared indices, the approximant dyadic with b fractional bits, an error divisible by 2^q (q>=1), norm error L, and alpha+beta<1, where alpha=log2(1+3||L||/||Y||), beta=b/(b+q). For the asymptotic per-copy conclusion require b/q→0, relative norm error→0, and only subexponentially many restricted wire summands. No blanket statement for arbitrary tensors.
3. Dec 14 simultaneous comparison claims one common geometric functional H and a probability law at each prime, not a fresh supremum per tensor. For every nonzero integral placed tensor, lambda>0, P_lambda≤H individually and sum_p E(H−P_lambda)≤lambda h_infty. Holding the same realization across related tensors is decisive for subtracting two losses before averaging. A scalar or individual matrix calculation cannot establish existence of those laws for higher tensors.
4. In the limit system, windows have measure dω(n) dr/r; increments are ∫(g−f)_+ dμ. Independent fresh ring inputs recorded only at floor zero, fixed finite exponent support, and prescribed iterated limits are essential to the polynomial increment formula ∫(F−β/r)_+ dμ, β=min nonconstant coefficient rescaled valuation. Finite-field x^p−x is a useful negative control: unit nonconstant coefficients, yet the function vanishes on all F_p. This is not a counterexample to the limit theorem.
5. BSD uses the compatible common sections, synthetic intersections and window/correlation machinery; the exact normalized Frobenius prime-power trace sum is distinct from raw prime circles and from Euler-series coefficients. The central-limit/rank comparison requires analytic estimates, uniformity and actual point recovery, not just finite local data.

## Independent deductions and controls (no BSD hypothesis)

### Matrix height comparison, with a stronger elementary bound

For an integral nonzero matrix A of rank r, let d_i>0 be its r nonzero Smith factors, D=∏d_i. At a prime p, the finite-scale rank loss is

    ell_p = log(r / sum_i p^(-lambda*v_p(d_i))),   lambda>0.

AM–GM gives ell_p ≤ (lambda/r) sum_i v_p(d_i) log p. Consequently Σ_p ell_p ≤ (lambda/r) log D, by unique factorization. D is the gcd of all maximal minors, and some is nonzero. Cauchy–Binet (or the product formula for nonzero singular values) gives D² ≤ sum of squares of maximal minors = ∏sigma_i². AM–GM on those r squared singular values yields D² ≤ (||A||_F²/r)^r. Putting the two bounds together:

    0 ≤ Σ_p ell_p ≤ lambda (log||A||_F − 0.5 log r).

This strengthens the stated matrix example only; it is not a proof of the general placed-tensor theorem. For integer lambda the implemented control raises positive ratios to integer powers and works in Fraction arithmetic, avoiding logs/round-off.

### Cut-integral obstruction

At sites 0,1,2, put one shared d-valued label on the first two sites and one on the last two, as two *different summands* with disjoint local blocks at every site (trivial factors allowed). Each summand has one active interval cut of rank d and one of rank 1, hence integrated base-2 log-rank log2 d. The direct sum has rank d+1 at both cuts. Therefore

    2 log2(d+1) > log2 d + 2    for d>1

because (d+1)^2−4d=(d−1)^2>0. This explains why a cut integral cannot be substituted for a true additive-before-log spectral functional in a trace argument. Do not conflate this counterexample with equal per-cut rank patterns of tensors.

### Frobenius and frequency overlap

The characteristic roots x,y of X²−a_p X+p give the power traces T_0=2, T_1=a_p, T_(j+2)=a_p T_(j+1)−p T_j by direct expansion. In particular T_2=a_p²−2p, whereas the reciprocal Euler-polynomial series coefficient is a_p²−p. At good p, point counting over F_(p²) independently checks T_2=p²+1−#E(F_(p²)). For a_p=0 all odd traces vanish and even ones alternate; do not assume nonzero adjacent covariance.

For integer L≥0 and shift u∈Z, |[0,L)∩([0,L)−u)∩Z|=max(0,L−|u|), by counting the consecutive overlap. The analogous Lebesgue identity follows from interval endpoints. This gives the triangular weight for logarithmic shifts j log p, not a theorem about the prime-sum limit.

### Regression coverage

Run `python -m unittest discover -s tests -v` at repository root.
Six test methods: 250 nonsingular (a,b,p) combinations with p∈{5,7,11,13,17,19} and directly constructed quadratic extensions; 2,511 discrete overlap cases; 1,875 matrix-scale certificates (624 nonzero integer 2×2 matrices in [-2,2] at 3 scales, and three further matrices); 98 cut counterexamples; 8 prime-field polynomial controls plus boundary tests. The finite matrix and point-count results are not exhaustive proofs over all matrices/elliptic curves.

The new Lean module is separate from Curvy.lean; it targets the generic two-root algebra identity, trace-square distinction, cut-integral obstruction and two-weight AM–GM. No external mathematical claims are imported.

## BSD proof verification receipt

- Challenge: [ComparatorChallenges/BSD.lean](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/ComparatorChallenges/BSD.lean) blob c3ea383b41d990a4c104ffecf493d81a6cd90494.
- Solution: [WeakBSD.lean](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/BSD/WeakBSD.lean) blob b721dd449544af9721b6bc31a0a862203723887d.
- Target: `WeierstrassCurve.Affine.Rat.weakBSD` for every elliptic affine Weierstrass curve over Q. The proposition requires a meromorphic continuation agreeing with Mathlib’s L-series on Re(s)>3/2, whose order at 1 is the Z-finrank of the elliptic point group.
- The final wrapper proves the Euler-factor/Mathlib series agreement, then invokes RADCOM.main; the assembly uses `of_bounds` with EllipticRank.Upper and RADCOM.Lower. The frozen MainStatement specifies a finite **natural-number** analytic order equal to a cardinal algebraic rank, guarding against an infinite-rank coercion. The challenge placeholder is intentional. There is no direct admission in the solution wrapper.
- Its actual in-repository import closure is approximately 14,694 local Lean modules (text-based import walk) plus 1,092 distinct external import names. No missing OAI imports or explicit admission/axiom tokens found in the comment-stripped scan; this is triage, NOT a transitive axiom check or proof replay.
- Toolchain v4.34.1, mathlib d13f23b723b8a846827a245b89c10fc7d3f11612; pinned manifest blob 96a8aea368379c8c445bd622c6b98fde7659f45e. The upstream Lake configuration applies explicit reviewed compatibility-patch hooks. Preserve all dependency pins and report any drift.
- Comparator configuration permits exactly propext, Classical.choice, Quot.sound; enable_nanoda=false. No definition holes. Comparator source d03acab154d269c06e60e4de7e4cc85deebff94b (4.34 series) and exporter 076e8e57707e813375e8f9da8bf989799ace9680 built with 4.34.1. Landrun release checksum checked but required systemd user scope cannot be started in the local executor (operation not permitted).
- Full target and actual `#print axioms` pending: see verification log below. Do not assert that this theorem is kernel-checked independently or extrapolate the companion RH/Sha/formula results.
- Reproduce on isolated, disk-rich Linux using `scripts/verify-upstream-bsd.sh`, with the three genuine checker tools and retained source revision. It fails on dependency drift and does not replace Landrun with a no-op.

## Gates before promoting claims

1. Resolve dependency setup with exact manifest; create an isolated execution host supporting required sandbox controls (and enough disk/RAM/time for the selected enormous closure).
2. Run actual Comparator config, preserve stdout, exit status, theorem declaration and permitted-axiom report; independently match Mathlib definitions. If it fails, distinguish resource failures from type errors or mathematical encoding problems.
3. Only after passing, promote rank equality over Q; not the stronger leading coefficient over Q, general number fields, symmetric-power RH or arbitrary-dimensional Tate.
4. Study whether joint local windows admit useful Curvy operator models. Require actual spectral identification and independently controlled error. The independent prime-circle mismatch on main remains intact.

## Local execution log — 2026-12-19

| Check | Result |
|---|---|
| Source/challenge and manifest Git blobs matched the pinned checkout | PASS |
| Lean 4.34.1 installation | PASS (Lean commit 5045d0056413266e57c625dcd7c365b10e377c52) |
| Comparator and lean4export build on Lean 4.34.1 | PASS (21 build jobs) |
| Landrun 0.2.0 release checksum and version | PASS |
| Comparator-recommended `systemd-run` scope | BLOCKED, exit 1: `Failed to connect to user scope bus via local transport: Operation not permitted` |
| Upstream `lake update` | INCOMPLETE: compatibility hooks ran; pinned mathlib and several other dependencies checked out; stopped during complexitylib clone (interrupt exit 130) given the isolation blocker and disk constraints. Final manifest comparison not reached. |
| Upstream Comparator BSD theorem replay | NOT RUN: dependency materialization and scope prerequisite incomplete |
| Upstream `#print axioms` | NOT RUN: no verified solution artifacts |
| Curvy independent Python controls | PASS: 6 test methods, all enumerated finite cases |
| BSD reproduction script shell syntax | PASS (`bash -n`); full run remains pending |

A successful installation, a successful checker build, and a source scan are not
proof verification. The upstream claim remains at source-audited, replay-pending
status in this branch. The local scope failure is an environment limitation, not
a detected defect in the mathematics.

Curvy Lean 4.36.0: after correcting the zero-exponent normalization in the
new recurrence proof, `lake build Curvy.ArithmeticTensorControls Curvy` completed
successfully (7418 jobs). Existing `Curvy` target built without changes.
`lake env lean` on a fresh file importing the new module and printing axioms
returned exit 0:

```
'Curvy.ArithmeticTensorControls.powerTrace_roots' depends on axioms: [propext]
'Curvy.ArithmeticTensorControls.trace_square' depends on axioms: [propext]
'Curvy.ArithmeticTensorControls.cut_integral_not_softmax' depends on axioms: [propext, Classical.choice, Quot.sound]
'Curvy.ArithmeticTensorControls.two_weight_AMGM' depends on axioms: [propext, Classical.choice, Quot.sound]
```

These are local kernel results, not the upstream BSD result. The matrix height
bound above is an independent mathematical derivation; its exact finite
certificates and two-weight AM–GM are checked separately, not a full Lean
formalization of the general matrix inequality.
