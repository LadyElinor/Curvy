# Compiled aligned-stage input closures

This checkpoint audits the concrete inputs used by the upstream
`Tape.Label.Phase.aligned_stage` theorem, without claiming the theorem itself.
The checkout is `openai/math` at `a2bbc6fd79ca59f967fa6599169d1e688ca75185`,
with Lean 4.34.1 commit `5045d0056413266e57c625dcd7c365b10e377c52` and
Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`.

## Verified slice

The seven roots below compiled with `-DautoImplicit=false -DwarningAsError=true`
under the isolated Lake build. The combined build reached 3,904 jobs.

* `HaveTapeSource.Source`
* `HaveTapeWire.Wire`
* `HaveReversePlaces.ReversePlaces`
* `PrimeMotion.ReverseMotionValid`
* `Arith.ReversalAPI.ReversalClosure`
* `RecoveryClosure`
* `ClosureKernel`

The source-plan closure has 812 pinned upstream blobs and 153 external import
names. Normal and `python -O` plans are byte-identical (SHA-256
`442296f2ac5c966e4d4d552d8a46e093555a380c37d45c3e351b498aedb98641`). The
static controls pass in both modes. The exact receipt is
`aligned-input-receipt.json`.

## Independent checks

`ReplayExact.lean` invokes the pinned compiler's
`LeanChecker.replayFromImports` for each of the seven roots; all seven emitted
`PASS replay` and exited successfully. A separate `Paths.lean` reference-graph
scan found only `propext`, `Classical.choice`, and `Quot.sound` for the audited
theorems, with the expected implementation paths through source translation,
wire closure, reversal, recovery, and kernel construction. No `sorryAx` or
project-added axiom was found.

## What remains open

The attempted expansion to `RichClosure` and `Packet.EnergizationClosure` was
stopped by `ENOSPC` after 3,913/3,936 jobs. That is an infrastructure boundary,
not a proof result. `TransferProof.aligned_stage`, epoch richness,
energization, and `HaveTapeTransfer.ClosureTransfer` remain source-inspected
and uncompiled. The upstream theorem still assumes a coherent ambient phase,
reversal, horizon and all-width wire family. This checkpoint does not identify
those data with Curvy's discriminant-229 factors, and it establishes no RH,
GRH, positivity, or independent global spectral multiplicities.

Reproduction:

```sh
export PATH="$LEAN434/bin:$PATH"
export LEAN_NUM_THREADS=2
python research/tensor-audit/aligned_inputs_plan.py "$MATH" > /tmp/aligned-input-plan.json
python -O research/tensor-audit/aligned_inputs_plan.py "$MATH" > /tmp/aligned-input-plan-opt.json
cmp /tmp/aligned-input-plan.json /tmp/aligned-input-plan-opt.json
python research/tensor-audit/aligned_inputs_controls.py
python -O research/tensor-audit/aligned_inputs_controls.py
lake build OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeSource.Source \
  OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeWire.Wire \
  OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveReversePlaces.ReversePlaces \
  OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.ReverseMotionValid \
  OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReversalAPI.ReversalClosure \
  OAI.NumberTheory.Langlands.ArithmeticIntersections.RecoveryClosure \
  OAI.NumberTheory.Langlands.ArithmeticIntersections.ClosureKernel
```
