# Actual rank and row closures; aligned-stage dependency audit

1 January 2027. Upstream: [openai/math a2bbc6fd79ca59f967fa6599169d1e688ca75185](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185).
Curvy base: draft #30, `c8d8edcbdc91c374dc2733a3dc908451226c16a7`,
tree `7bdaee8c6bda87648e53a09e566b5f87e3940160`. Continue the
[height-anchor audit](height-anchor.md). No upstream source changes.

## Rank and row: what is constructed

The following locators are relative to
`lean/OAI/NumberTheory/Langlands/ArithmeticIntersections/`.

- `HaveTapeRank/Rank.lean`: the actual proof supplies
  `HaveTapeDepth.proved`, `Arith.EvalRank.proved` and `tapeRankProof`.
  The evaluator closure uses state-simplex, dispersion, strip variance and
  the LMS completion, revaluation, convolution and dichotomy closures.
  `HaveTapeDepth/Depth.lean` likewise uses the actual evaluation rank.
- `RankProof.lean`: `PrePhase.local_payment` integrates the local
  interval payment at a retained prime; `PrePhase.singleCharge` invokes
  the separator charge with the fixed global excess bound. Each finite
  set of primes is admissible for this bound, with omitted measure zero.
  `tapeRankProof` constructs the rank interface by
  `Tape.Label.fromCharge`; `Tape/Label/RankAnalytic.lean`
  first obtains the probe and then uses the horizon hypothesis to
  establish interpolation.
- The generic rank is exactly the positive tape multiplier times
  max(width − profile mass, 0). It depends only on mass, not the
  profile shape. At equality with the mass the rank is zero.
  Above saturation the signed difference at two widths is the multiplier
  times their signed width difference. Even equal rank does not identify
  cuts: the structural kernel meet/join result requires label/tape laws,
  interpolation, and a width fitting the supremum profile.
- `HaveTapeRow/Row.lean` uses `Arith.EvalRank.proved`,
  `HaveTapeDepth.proved` and `tapeRowProof`. The private
  `rowProof` in `RowProof.lean` obtains broad contact using the
  reservoir cap and `contact_result`, projection using the suffix and
  projection bounds, and the paired lower bound using `pair_bound`.
  The separate `Tape.gradeProof` handles grade confinement.
- The broad contact property has a fixed prime, evaluation map and
  profile cap, then an eventual width threshold and positive local
  depth. The alternative short-window condition `FitsPairs` restricts
  each positive orbit occupant to at most one later positive occupant,
  with the specified aperture budget. Broad contact includes the actual
  and specialized columns and the signed four-profile excess. Projection
  and pair bounds are different statements with their own premises.
  Finite intersection of eventual width filters gives a simultaneous
  width for a finite retained set, but the positive depth may depend
  on the prime; no infinite uniform width follows.

### A finite model's horizon limitation

`PrimeMotion.Horizon` is not just a promise of local Frobenius.
Under `HorizonLaw.lean`, for a continuous compactly supported test h,

    horizonSum(ν,h,y) = Σ_p (log p)/p ∫ h(log p − y,g) dν_p(g)

must tend, as y → +∞, to the integral of h against Lebesgue time
measure times Haar probability. For omitted primes ν_p = 0.
If the retained set is finite, take an upper bound B on its log-primes.
For a test vanishing whenever time < c, every contribution is zero at
y ≥ B − c + 1. Thus the sum is eventually zero even if the local
measures and return elements are nontrivial. An explicit compact
continuous test with nonzero target integral contradicts the horizon
law. This obstruction concerns finite retained sets, not an infinite
arithmetic realization, and not the Curvy finite-window formula itself.

## Source-only map of the aligned global stage

`Tape/Label/Phase/TransferProof.lean` proves the *conditional* statement
`Phase.aligned_stage`: given an ambient arithmetic R and a valid
phase v, there exist S and a stage T with Indisc, Rich, and
Energized (l.source.height) (l.energy).

1. Obtain a reversal r of R, its ambient instance, and reversed places
   and motion by v.motion.exists_reverse. The reversed horizon is
   inherited via `hr.horizon`, not built from finite local factors.
2. Form a wire Q(n) = l.wire r (levelWidth n) at each positive width.
   `HaveTapeWire.proved` relies on actual rank and evaluator closures,
   and proves wire goodness using reversed evaluation/specialization
   transport and the identity comparing their gaps. The separate
   `HaveTapeSource.proved` packages actual window translation, rank,
   row and evaluation laws.
3. Apply `EpochTheoryPlus.stage` to reversed motion validity, the
   reversed horizon and **all** the good wires. It produces stage
   data, indiscernibility, richness, and a normalized price identity.
   `RichClosure.epochTheoryPlus` uses `Packet.outcomeAPI`,
   evaluation rank and the rich-stage builder. The construction is
   not a finite list of widths or a stage chosen from L-function zeros.
4. Align at the concrete Pack at level 0 (width 1). Reverse the cut
   and apply the reversal degree law and neutrality to recover the
   original tape height. The reversed wire rank is multiplier ×
   pack size. The normalized epoch price therefore agrees after
   cancelling the positive finite multiplier in ENNReal. The
   equality has to hold for **every** profile, not just a basis,
   prime coefficient or finite test list. Apply `Phase.align`.
5. The energization input is supplied by `Packet.energization`,
   via certification: law/interpolation, recovery, tail, saturation,
   sections, detection and stabilization. Kernel and recovery
   closures are separate actual dependencies.
6. `HaveTapeTransfer/ClosureTransfer.lean` applies the aligned-stage
   theorem and then `Tape.Label.finalize_phase` using actual rank,
   row and excess. This is the full transfer interface, not simply
   the previously replayed height alignment.

The global input is not removed by this chain: Phase extends PrePhase
with a horizon; PrePhase includes validity of tape, motion and labels,
separation, inclusion of retained primes and local conditions. Ambient
arithmetic and the availability of these coherent data are essential.
The stage theorem then provides a global comparison for that phase.
It does not by itself identify Curvy's finite determinant quotients,
class character or independent global multiplicity space with the
upstream stage. No RH, GRH, positivity, or completed spectrum follows
from this audit. A finite set of the ramified/unramified 229 controls
would fail the horizon test above. The next crossing is a concrete
infinite phase and a refinement-preserving map preserving actual cuts,
height, time and multiplicities.

The pinned source plan separately records the full import closure of
the aligned stage and individual implementation roots. Its source-blob
checks do not replay the stage. Keep the verification receipts below
distinct from this source map.

## Historical partial checkpoint (#31) and reproduction

Use the same read-only upstream revision and isolated Lean 4.34.1
environment as the prior audit. The compiler commit is
`5045d0056413266e57c625dcd7c365b10e377c52`, Mathlib is pinned to
`d13f23b723b8a846827a245b89c10fc7d3f11612`. The previous height-anchor
receipt SHA-256 is
`97734e51c8a50acd243caa610a79753d078337bcaafdb74af4d528df10c79f1f`.

Source plans, both reproduced byte-for-byte under `python -O`:

```sh
export PATH="$LEAN434/bin:$PATH"
export LEAN_NUM_THREADS=2
python research/tensor-audit/rank_row_slice.py plan "$MATH" > /tmp/rank-row-plan.json
cmp /tmp/rank-row-plan.json research/tensor-audit/rank-row-source.json
python research/tensor-audit/aligned_stage_plan.py "$MATH" > /tmp/stage-plan.json
cmp /tmp/stage-plan.json research/tensor-audit/aligned-stage-source.json
python research/tensor-audit/rank_row_controls.py
python -O research/tensor-audit/rank_row_controls.py
```

The complete stage transfer closure has 1,498 OAI source modules and
234 distinct external import names; the rank and row roots have 378
and 350 source modules respectively. Their union has 404.
The source plan includes exact Git blob checks for each reached file,
not proof verification. No later upstream revision was detected during
the initial remote check for this run.

The local exact controls pass: 192 rank probes, 768 signed width
differences, 129 clipping mutations, 24 strict-boundary mutations,
26 omitted-multiplier mutations, nine F2 joins, 64 finite width
prefixes, and 64 finite horizon probes plus a translation-sign control.
These are independent finite algebra checks, not actual models of
the tape, measure, or epoch stage. All 34 existing Curvy controls
passed together with their optimization refusal checks.

For the actual Lean proof slice, `RankBridge.lean` and `HorizonBridge.lean`
compiled with `-DautoImplicit=false -DwarningAsError=true` against the
isolated upstream artifacts; the actual `HaveTapeRank.Rank` and
`HaveTapeDepth.Depth` targets built with the same Lake proof options.
The [exact probe](RankAxioms.lean) produced
[16 reports](rank-axioms.txt) of exactly propext, Classical.choice and
Quot.sound, including the upstream rank/evaluation/charge roots and the
eight local theorems. This establishes elaborated, axiom-audited
statements for the rank and finite-horizon claims above, not a completed
independent replay of the entire upstream transfer.

The complete follow-up gate is:

```sh
python research/tensor-audit/rank_row_slice.py setup "$MATH" "$BUILD"
# Or reuse the already configured exact isolated build.
python research/tensor-audit/rank_row_slice.py audit "$MATH" "$BUILD" \
  > /tmp/rank-row-receipt.json
```

The standard gate retains the previously verified `leanchecker -v`
and dependency-path checks. A resource-constrained exact-import replay
probe (`ReplayExact.lean`) was also attempted with the pinned
LeanChecker function; it is a diagnostic candidate, not a successful
replay or a replacement for the standard gate. No full Curvy
integration gate is claimed for this separate research-only checkpoint;
its library, toolchain and manuscript are unchanged.

**Historical verification boundary at #31 stop:** resource pressure required reducing
Lake concurrency; the actual rank and grade roots compiled, but the
row root still had eight missing module artifacts (listed in the
[partial receipt](rank-row-partial-receipt.json)). Both exact replay
attempts were interrupted before a PASS, and compiled dependency-path
checks were not run. `RankRowBridge.lean` and the combined slice driver
are explicitly pending candidates, not verified theorems. The full
aligned-stage root was not built. The source plan identifies 1,498
modules and the next stage slice (reversal, wire, source, recovery);
do not start the full stage until the rank/row audit gate is complete.
The interruption is a resource/scheduling limitation, not a mathematical
counterexample to either upstream theorem. Resume from the isolated,
partially built artifacts if available, otherwise reproduce from
the pinned exact setup. No previous proof receipt has been changed.


## Completed rank/row proof gate (follow-up to #31)

1 January 2027. Base `9d18d7b82e542c210b9f03df9f01f21a6bc95de0`;
base tree `22c94fe11978d8712b732e891417fb2f3fbb43bd`.
The [partial receipt](rank-row-partial-receipt.json) above remains
historically accurate and is preserved unchanged. The full
rank/row proof gate has now passed.

- The eight missing row modules built in 3,427 Lake jobs. The actual
  `HaveTapeRow.Row`, `RowProof` and earlier rank root are compiled.
- The complete exact-source slice built with 3,784 jobs. The four
  isolated local bridge modules compiled with autoImplicit=false and
  warningAsError=true. The source plan matches the partial receipt
  and is byte-identical under normal and optimized Python.
- The [full receipt](rank-row-receipt.json) covers 520 pinned upstream
  source blobs, 159 external names, exact package revisions, 23
  axiom reports (only propext, Classical.choice, Quot.sound), 14
  independent kernel replays and seven compiled reference-graph
  scans. SHA-256:
  `a45bd03edcc8ca14f40f6b78b675afd048b8eebff6e289d2e7baa03e6c15de0b`.
  [Gate log](rank-row-gate.log):
  `ab2aea36a3e52ec53cc2c6b60f5ebaaa52a65c5d26de0a105efd6aae34f01760`.
- The original full driver was interrupted after its successful build
  while importing/replaying without progress output. The opt-in
  exact-module mode uses the pinned compiler's unchanged
  `LeanChecker.replayFromImports` function (the same function used by
  `leanchecker -v` on each exact module), requires exit zero and the
  precise PASS line for every selected module, and logs each completed
  replay. The module-mode probe checks precisely the same declarations
  and axiom lists. Missing-module and empty-name negative controls
  both failed with no PASS (commands below). The historical drivers retain their
  original default mode; no axiom filter or dependency-path check
  is weakened. This is replay into each module's imported environment,
  not a fresh replay of every declaration of the full upstream graph.
- The normal and optimized source plans and exact independent finite
  controls agree. The 34 existing Curvy controls and their optimization
  refusal checks pass; no Curvy library, pins or manuscript changed.

The seven compiled dependency scans trace the actual rank closure
through tapeRankProof, depth and evaluator proofs, fromCharge, the
separator charge and the excess-map estimate; the actual row closure
through tapeRowProof, depth/evaluator and gradeProof; the two height
wrappers through the actual rank and row closures, finalization and
Phase.align; and the finite row, kernel meet and finite horizon lemmas
through their named implementation dependencies.

In particular `RankRowBridge.lean` is no longer a pending candidate.
The actual row and grade laws are available under their stated
geometric hypotheses. For any finite retained set, broad contact is
available at a single eventual common width, with a positive depth
that may depend on the prime. With a valid phase, the actual rank,
row and excess closures discharge those interface assumptions in
both previous height-transfer statements. The first still requires a
height law; the second still requires the source, recovery, kernel,
energization, stage and whole-profile price anchor inputs. None of
these statements constructs a phase from Curvy's finite determinants.

Reproduce the gate with the exact pinned isolated environment:

```sh
export PATH="$LEAN434/bin:$PATH"
export LEAN_NUM_THREADS=2
python research/tensor-audit/rank_row_slice.py audit "$MATH" "$BUILD" \
  > /tmp/rank-row-receipt.json 2> /tmp/rank-row-gate.log
cmp /tmp/rank-row-receipt.json research/tensor-audit/rank-row-receipt.json
```

Exact replay negative controls, in the same isolated build, with
`$CURVY` the absolute Curvy checkout:

```sh
cd "$BUILD"
if CURVY_EXACT_REPLAY=CurvyAuditMissingReplaySentinel lake env lean -DwarningAsError=true "$CURVY/research/tensor-audit/ReplayExact.lean" > /tmp/missing.log 2>&1; then exit 1; fi
if CURVY_EXACT_REPLAY='' lake env lean -DwarningAsError=true "$CURVY/research/tensor-audit/ReplayExact.lean" > /tmp/empty.log 2>&1; then exit 1; fi
if grep -q 'PASS replay' /tmp/missing.log /tmp/empty.log; then exit 1; fi
grep -F 'unknown module prefix' /tmp/missing.log
grep -F 'invalid module name' /tmp/empty.log
```

**Next dependency.** The aligned global stage and full transfer are
still source-inspected only. Start with HaveTapeSource, HaveTapeWire,
HaveReversePlaces, ReverseMotionValid and RecoveryClosure. These
overlapping roots were inventoried in the source plan; their mathlib
imports were available at #31's stop. Then build and replay the
reversal, epoch/richness, outcome, stabilization/energization and
kernel closures and the actual aligned_stage/HaveTapeTransfer roots.
The larger source closure includes 1,498 OAI modules; resource
headroom must be checked before attempting it. There is no claim of
RH/GRH, positivity, a concrete Curvy phase, or a resolved reciprocity
or independent global spectral realization.
