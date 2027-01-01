# Compiled aligned-stage input closures

This checkpoint audits the concrete inputs used by the upstream
`Tape.Label.Phase.aligned_stage` theorem, without claiming the theorem itself.
The checkout is `openai/math` at `a2bbc6fd79ca59f967fa6599169d1e688ca75185`,
with Lean 4.34.1 commit `5045d0056413266e57c625dcd7c365b10e377c52` and
Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`.

## Verified slice

The nine roots below compiled with `-DautoImplicit=false -DwarningAsError=true`
under a resource-aware isolated Lake build. The energization target completed
all 3,766 jobs after the earlier workspace-exhaustion attempt was moved off the
nearly-full workspace filesystem.

* `HaveTapeSource.Source`
* `HaveTapeWire.Wire`
* `HaveReversePlaces.ReversePlaces`
* `PrimeMotion.ReverseMotionValid`
* `Arith.ReversalAPI.ReversalClosure`
* `RecoveryClosure`
* `ClosureKernel`
* `RichClosure`
* `Packet.EnergizationClosure`

The source-plan closure has 1,477 pinned upstream source blobs and 234 external
import names. Normal and `python -O` plans are byte-identical (SHA-256
`792e2790569ae8d3fe80f1f7cd2dc29a7d1af20379c02c1a4614b95e112a3f43`; manifest
SHA-256 `b0848e3682e0e50761a717d4ea92a40321db8d695a22d3790b3e8b8b13814168`).
The static controls pass in both modes. The exact receipt is
`aligned-input-receipt.json`.

## Independent checks

`ReplayExact.lean` invokes the pinned compiler's
`LeanChecker.replayFromImports` for each of the nine roots; all nine emitted
`PASS replay` and exited successfully. A separate `Paths.lean` reference-graph
scan found only `propext`, `Classical.choice`, and `Quot.sound` for the audited
theorems, including `epochTheoryPlus`, `Packet.certification`, and
`Packet.energization`; the energization path reaches `Packet.certification`.
No `sorryAx` or project-added axiom was found.

## What remains open

`RichClosure.epochTheoryPlus` and `Packet.EnergizationClosure.energization` are
now compiled and replayed. `TransferProof.aligned_stage` and
`HaveTapeTransfer.ClosureTransfer` remain source-inspected and uncompiled. The
upstream theorem still assumes a coherent ambient phase,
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
  OAI.NumberTheory.Langlands.ArithmeticIntersections.ClosureKernel \
  OAI.NumberTheory.Langlands.ArithmeticIntersections.RichClosure \
  OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.EnergizationClosure
```
