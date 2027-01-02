# Compiled aligned-stage closure

This checkpoint audits the concrete inputs and the upstream
`Tape.Label.Phase.aligned_stage` theorem itself.
The checkout is `openai/math` at `a2bbc6fd79ca59f967fa6599169d1e688ca75185`,
with Lean 4.34.1 commit `5045d0056413266e57c625dcd7c365b10e377c52` and
Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`.

## Verified slice

The thirteen roots below compiled with `-DautoImplicit=false -DwarningAsError=true`
under a resource-aware isolated Lake build. The full `TransferProof` target
completed all 4,903 jobs after the earlier resource-exhaustion attempt was moved
off the nearly-full workspace filesystem.

* `HaveTapeSource.Source`
* `HaveTapeWire.Wire`
* `HaveReversePlaces.ReversePlaces`
* `PrimeMotion.ReverseMotionValid`
* `Arith.ReversalAPI.ReversalClosure`
* `RecoveryClosure`
* `ClosureKernel`
* `RichClosure`
* `Packet.EnergizationClosure`
* `Tape.Label.Phase.TransferProof`
* `HaveTapeTransfer.ClosureTransfer`
* `Tape.Label.Phase.Height`
* `ModesClosure`

The source-plan closure has 1,694 pinned upstream source blobs and 314 external
import names. Normal and `python -O` plans are byte-identical (SHA-256
`f0d642eb0d91e7e41ffbd1d41760ba8833ab4cf3d4cd48d426d7db8831912c4c`; manifest
SHA-256 `b0848e3682e0e50761a717d4ea92a40321db8d695a22d3790b3e8b8b13814168`).
The static controls pass in both modes. The exact receipt is
`aligned-input-receipt.json`.

## Independent checks

`ReplayExact.lean` invokes the pinned compiler's
`LeanChecker.replayFromImports` for each of the thirteen roots; all thirteen emitted
`PASS replay` and exited successfully. A separate `Paths.lean` reference-graph
scan found only `propext`, `Classical.choice`, and `Quot.sound` for the audited
theorems, including `epochTheoryPlus`, `Packet.certification`, and
`Packet.energization`, and `Tape.Label.Phase.aligned_stage`; the aligned-stage
path reaches the compiled energization and epoch-richness closures. No `sorryAx`
or project-added axiom was found. `HaveTapeTransfer.proved` also replays and its
path reaches `Tape.Label.Phase.aligned_stage`.
The height-transfer module replays both height theorems. The earlier
modes root scan recorded axiom dependencies only. It did not query named targets.

## From a phase to a spectrum

The corrected interface matters. In ModesClosure.lean the theorem modesTheory
has conclusion ModesTheory and takes no signed or resolver hypothesis.
Its proof installs signedTheory and resolverTheory locally. In ModesAPI.lean
the **method** spectrum_energy takes IsSpectralEnergy. TransferAPI.lean
obtains this premise from a phase via HaveTapeTransfer.result.

PhaseSpectrum.lean uses the same phase twice. One projection of transfer_height
gives affine height. The other branch applies IsSpectralEnergy.spectrum to
the phase's spectral energy. The exceptional set is the complement of retained.
Both conclusions refer to the same label and motion. This conjunction alone
does not show that the height determines the spectrum.

In Spectrum.lean, IsSpectrum includes a lower mass bound at support points
(2π after multiplication by representation dimension, strengthened to 4π
at zero for real type). Neither bound gives an equality with zero multiplicity.
The next comparison needs an actual phase for the arithmetic example and
a measure comparison with an independently specified zero divisor.

The old optimized marker run skipped Python assertions. The replacement
compares the ordered roots with the probe and receipt, then deletes each
marker in memory and requires rejection. These are textual controls only.

## What remains open

`RichClosure.epochTheoryPlus`, `Packet.EnergizationClosure.energization`,
`TransferProof.aligned_stage`, `HaveTapeTransfer.proved`, the two height
theorems `transfer_height_aligned` and `transfer_height`, and `modesTheory` are
now compiled and replayed. The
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
  OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.EnergizationClosure \
  OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Phase.TransferProof \
  OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeTransfer.ClosureTransfer \
  OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Phase.Height \
  OAI.NumberTheory.Langlands.ArithmeticIntersections.ModesClosure
```

### Reproduce the conditional phase theorem

From the parent of Curvy, lean434 and the isolated upstream-build with
the thirteen dependencies already built, run the following commands.
Inspect the graph output for every target since Paths prints unreached
targets without failing. The receipt records the observed paths.

```bash
set -e
cd upstream-build
export PATH="$PWD/../lean434/bin:$PATH" LEAN_NUM_THREADS=1
A=../Curvy/research/tensor-audit
N=OAI.NumberTheory.Langlands.ArithmeticIntersections
lake env lean -DautoImplicit=false -DwarningAsError=true -R $A -o .lake/build/lib/lean/PhaseSpectrum.olean $A/PhaseSpectrum.lean
CURVY_EXACT_REPLAY=PhaseSpectrum lake env lean -DwarningAsError=true $A/ReplayExact.lean
lake env lean -DwarningAsError=true --run $A/Paths.lean PhaseSpectrum $N.curvyPhaseSpectrum $N.HaveTapeTransfer.proved $N.modesTheory $N.signedTheory $N.resolverTheory $N.Tape.Label.Phase.aligned_stage > ../phase.log
cat ../phase.log
! grep '^unreached ' ../phase.log
```

The new module is external to the Curvy library. Running
`python scripts/verify.py` from Curvy passed 34 controls and their
optimization refusals, then stopped at lake build because the Curvy
toolchain (4.36.0) was unavailable. No full integration pass is recorded.
