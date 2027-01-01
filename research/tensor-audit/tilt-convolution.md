# Actual arithmetic tilt closure and its information boundaries

1 January 2027. Follow-up to [modes and waves](modes-wave.md).
Upstream [openai/math a2bbc6fd79ca59f967fa6599169d1e688ca75185](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185).
Curvy base: draft #28, `e3488207efe0d6bda2ce60b511cbdfe224e8d666`,
tree `026881e244881f634143d700b375b278e91ddc58`.
This is a pinned isolated upstream slice, not a Curvy integration or an
identification of the two arithmetic spaces.

## What arithmetic tilt actually supplies

The [first paper, arithmetic part](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/I/paper.tex#L2700-L2848)
describes the excess bound for local intersections, the charge of a local
lattice change, and the slope law characterized by the integrated upward
hinge (call payoff). It states that an infinite family of pairwise coprime
places in a *full* system allows the tensor convolution assertion to extend
to tilted degrees. The separate array realization invoked at lines
2995–3010 supplies the full system and prescribed local lattices. This slice
does **not** check that realization.

Under `lean/OAI/NumberTheory/Langlands/ArithmeticIntersections/Arith/`,
the actual declaration `HaveTiltTrick.proved` in
`HaveTiltTrick/TiltTrickClosure.lean` supplies the ambient interface without
assuming a tilt-theory instance. Its argument still takes an arithmetic
category R with `Full R` and a sequence of pairwise coprime places. The
interfaces in `Full.lean`, `Ambient.lean` and `AmbientAPI.lean` distinguish:

- `Full R` already contains `Compatible R` (including neutral tensor and
  **untilted** slope convolution), `Complete R` and `IsDense R`.
- `Ambient R` includes compatibility, completeness and the additional
  tilted convolution law. `TensorList` specifies paired flags by strict
  external-product levels; the input lists are finite-step.
- `HaveCanSpec.proved` installs valid canonical specialization. The actual
  `Place.canSpec_good` uses the length/push laws, continuity and rational-cut
  density to extend intersection, join and tensor inequalities. There is
  no claim that arbitrary lattice data yield such a specialization.

The proof passes from a road of valid places to an ambient instance in
`TiltTrick/PairedTiltTrick.lean`. The following ingredients are distinct.

1. `Road.small_excess_rat` obtains a summable nonnegative sequence from
   `sum_weight_mul_excess_le`: the uniform bound is the degree of a torsion
   defect, and the finite sums over coprime places are bounded by that degree.
   `Road.small_excess` extends small weighted excess to arbitrary cuts
   using rank density and a fixed weighted interval width. This is a global
   arithmetic estimate on the category, not a consequence of the Euler
   factors alone.
2. Normalize a local change by `rate θ i = θ / weight(v_i)`.
   The actual `Road.weight_rate` gives weight times rate = θ. The
   `d_light` calculation separates the desired score increment from the
   error; `error_lim` and `error_lip` give pointwise decay and a rank
   distance bound. `TiltHeat.lean` promotes these to one-step profit
   inequalities and iterates them with step size C/n and quadratic barriers.
   `eventually_run_near` is uniform in strike t, not a finite set of
   strike values. `run` is an iterated eventually-far-out choice of
   places, not a fixed finite cycle.
3. `Road.eventually_single` realizes bounded score tilts in a projected
   state. The paired proof applies the three approximations (left, right,
   tensor) together and uses `joint_next` and the flag product compatibility.
   The actual ordinary bundles obey `Compatible.convolution`.
   `convolution` combines uniform profit closeness with the call-payoff
   convolution error bound (in **total mass units**) and the theorem
   `measure_ext_of_callPayoff` for all real strikes. Induction on a
   paired list and finite-step boundedness then give `Road.ambient`.

This establishes the conditional upgrade from ordinary to tilted slope
compatibility. It is not a proof of the initial untilted product law,
existence of a full arithmetic category, a global harmonic space, or
integral spectral multiplicity. In particular, the actual closure does not
directly use a zeta zero count as its input; the isolated tilt source graph
has no named OAI RH/HeckeLFunctions/CountingZeros import. This limited
source fact does not decide the dependencies of the full realization or
RH/Hecke proofs. The guide's historical finite Galois count, noted in the
earlier audits, remains a separate question.

## New Lean consequences

`TiltBridge.lean` compiles using the actual upstream declarations and the
previous `ModesWaveBridge`.

| Checked declaration (CurvyAudit) | Scope |
| --- | --- |
| place_not_coprime_self | A place cannot be coprime with itself: its window [0,1] is local and has strictly positive degree, whereas self-coprimality would make it zero. |
| coprime_places_injective, coprime_places_infinite | The sequence required by the tilt constructor is injective and has infinite range. Cycling a finite set of primes or local places cannot supply this exact interface. |
| road_weighted_budget | Sum of n normalized local step budgets c/n is exactly c, independently of the positive place weights. This is not the heat convergence proof. |
| ambient_from_full_road | The actual tilt closure produces Ambient from the displayed Full and coprime road hypotheses. |
| levelWave_after_tilt, wave_after_tilt | The actual tilt, modes and wave closure proofs now supply these interfaces. HaveTapeTransfer and (for the tower wave) HaveSC remain explicit. |
| joint_call_error | A quantitative three-law comparison: the joint error plus the two marginal errors multiplied by the relevant raw masses bounds the full discrepancy. |
| joint_call_limit | Arbitrarily accurate simultaneous approximations imply equality of the joint law and convolution under finite-mass/L1 hypotheses. |
| bounded_strike_blind | At every real cutoff a, two distinct raw mass-two laws agree on all calls at strikes t ≤ a, and have the same first moment. They differ at a+1. |

The finite-road result is an exact obstruction to reusing a finite set in
**this** upstream constructor, not to finite-prime calculations or all
possible independent global constructions. The upstream road remains a
legitimate infinite hypothesis. This is independent of the finite fixed
probability law obstruction at 229 in #28.

For the three-law comparison, write C_mu(t) = ∫ (x-t)_+ dmu(x).
If the approximating joint law is kappa' = mu' * nu', with uniform
errors at most a, b, d respectively for the two marginals and the joint
law, then

    |C_kappa(t) - C_(mu*nu)(t)| ≤ d + mass(nu)*a + mass(mu')*b.

The proof uses the actual `abs_callPayoff_conv_sub_le`. The limit lemma
takes a sequence of arbitrarily good realizations (existence for each
positive error tolerance), with the approximating left mass fixed,
then proves equality by call-payoff extensionality. This general corollary
does not establish that Curvy admits such realizations. It makes both
the joint requirement and the rank factors explicit.

The blind pair is delta_a + delta_(a+2) versus two copies of delta_(a+1).
For t ≤ a the hinges are affine and give the same value; at a+1 the calls
are 1 and 0. Thus even all strikes on a bounded-from-above set, plus
mass and first moment, need not determine a slope law. This is a
different test class from Curvy's finite height windows. It neither
weakens their checked error bounds nor implies anything about the zero
locations or spectral multiplicities. A cross-project comparison would
need a compatible actual global category/realization and a map carrying
the relevant slope or height laws into the harmonic construction;
matching a few local factors and finite test sums does not provide it.

## Independent exact controls

`tilt_controls.py` uses rational finite distributions with no spectral or
arithmetic-system hypotheses. It evaluates distinct-place checks, place
weight normalization, quadratic accumulation at scale C/n, the
three-law error bound at all support knots plus exterior probes, and
the blind-pair example. In the equal-mass case, hinge differences are
piecewise linear and the exterior values are constant below both supports
and zero above; thus the knot maximum gives the global finite-law gap.
The explicit independent/diagonal/anti-diagonal couplings of two
two-point laws have identical marginals in joint mass units, and the same
joint mass and first moment, but their sum calls at zero are 2,4,0.
The product pairing is necessary to the tensor-law assertion. The test
also rejects unweighted step sizes, fixed step errors, omission of mass
factors and omission of the joint error.

These are adversarial checks of the stated finite law comparisons, not
models of `Full R`, `Ambient R`, `IsSpectralEnergy`, or the height laws.

## Reproduction and verification

Base receipts verified before the run:
`modes-receipt.json` SHA-256
`a7d4c21fb8dfba9dc86bbb72257df8e23f7916a413f377767b0201e0d69802d4`;
`ramified-power-receipt.json` SHA-256
`9b407130665847e8c2e3f69b855a696cb877a1ea94db1a776e26c88509f18538`.
The upstream remote HEAD still matched the pinned revision at the start.
The exact separate Lean 4.34.1 compiler commit is
`5045d0056413266e57c625dcd7c365b10e377c52`, with Mathlib
`d13f23b723b8a846827a245b89c10fc7d3f11612`, the eight other pinned
package revisions in the receipt and the upstream manifest SHA-256
`b0848e3682e0e50761a717d4ea92a40321db8d695a22d3790b3e8b8b13814168`.

From Curvy root, with that compiler on PATH, upstream checkout MATH
(read-only) and prepared separate build BUILD:

```sh
python3 -B research/tensor-audit/tilt_slice.py plan "$MATH" > tilt-plan.json
python3 -B -O research/tensor-audit/tilt_slice.py plan "$MATH" > tilt-plan-opt.json
cmp tilt-plan.json tilt-plan-opt.json
python3 -B research/tensor-audit/tilt_slice.py audit "$MATH" "$BUILD" > tilt-receipt.json
python3 -B research/tensor-audit/tilt_controls.py > tilt-controls.log
python3 -B -O research/tensor-audit/tilt_controls.py > tilt-controls-opt.log
cmp tilt-controls.log tilt-controls-opt.log
```

For a fresh isolated build, use the driver's setup command before audit.
The targeted closure build (208 upstream sources, 146 new relative to
#28) succeeded in 3,267 jobs. The combined slice checked the content
identities of 954 pinned upstream source blobs, 374 external import names,
all exact dependency revisions, and built successfully in 4,962 jobs.
Compilation used the pinned warnings-as-errors configuration; local
modules were recompiled with `-DautoImplicit=false -DwarningAsError=true`.
Normal and optimized plans matched byte-for-byte.

[Machine receipt](tilt-receipt.json), SHA-256
`7a0994c54b69c5002b5ef64086a573a51218e90cb11c998aae5cd67c6ac8d469`:
25 axiom reports (15 upstream and ten local), 11 targeted kernel replays,
five actual body/type/constructor graph queries. Every reported theorem
has only propext, Classical.choice and Quot.sound, no sorryAx or added
axioms. The closure graph reaches HaveCanSpec.proved and
Place.canSpec_good, then Road.ambient, convolution, the actual
Compatible.convolution projection and measure_ext_of_callPayoff.
The paired proof graph reaches the uniform heat estimate, error limit
and the coprime excess summation. The local wave proof graph now reaches
actual tilt, modes and wave closures while still reaching the **interface**
HaveTapeTransfer.result. Neither that graph walker nor source inspection
is a substitute for whole-solution kernel replay.

The exact independent controls passed with byte-identical normal and
optimized output:

```
PASS 81 repeated-label roads, 24 injective permutations; 108 weighted budgets, 108 unweighted and 99 fixed-step mutants; 2187 joint laws, 14634 strike probes, 657 missing-mass and 693 missing-joint mutants; 189 bounded strikes; independent/diagonal/anti joint calls 2/4/0
```

All 34 Curvy independent controls passed normally and each refused
optimized Python as designed. No Curvy library module, verification
script, toolchain/dependency lock, manuscript theorem, claim concordance
or PDF is changed. This is an outside-library research checkpoint, not an
integration candidate; no fresh full clean Curvy build gate is claimed.
Nothing was merged or published as a paper.

## Next dependency

The remaining height transfer and countability closures are substantially
larger. A **source-header** plan (not a build) on the same pinned revision
counts additional OAI sources relative to this slice as follows:
`Tape.Label.TransferHeight` 64, `HaveTapeRank.Rank` 210,
`HaveTapeRow.Row` 202, `Tape.Label.Phase.TransferProof` 1,215,
`HaveTapeTransfer.ClosureTransfer` 1,216, and the full
`FundamentalCurve.HaveSCClosure` 7,703. The counts overlap, not additive.
The next tractable slice is TransferHeight: its source takes a
`HasHeightLaw`, then canonicalizes energy and proves the mixed, cap and
regularity consequences through rank/row and phase hypotheses; it does
not itself construct the aligned stage. The actual phase closure requires
reversal, epoch stage, wire, rank and row witnesses. Keep those inputs
visible until their proofs can be replayed, and use disk-conscious
isolated builds. The analytic Artin closure remains to be checked;
there has been no replay of the full RH or Hecke RH solution root.
All-prime cubic reciprocity, independent spectral existence in Curvy,
multiplicity comparison and finite-cutoff transfer remain open. No RH,
GRH, positivity or priority inference.
