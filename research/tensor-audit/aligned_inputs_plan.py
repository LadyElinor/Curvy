"""Pinned source closure for the compiled aligned-stage input slice."""
import json
import sys
from pathlib import Path
import slice as audit

audit.ROOTS = [
    audit.A + "HaveTapeSource.Source",
    audit.A + "HaveTapeWire.Wire",
    audit.A + "HaveReversePlaces.ReversePlaces",
    audit.A + "PrimeMotion.ReverseMotionValid",
    audit.A + "Arith.ReversalAPI.ReversalClosure",
    audit.A + "RecoveryClosure",
    audit.A + "ClosureKernel",
    audit.A + "RichClosure",
    audit.A + "Packet.EnergizationClosure",
    audit.A + "Tape.Label.Phase.TransferProof",
    audit.A + "HaveTapeTransfer.ClosureTransfer",
    audit.A + "Tape.Label.Phase.Height",
    audit.A + "ModesClosure",
]

if __name__ == "__main__":
    audit.require(len(sys.argv) == 2, "usage: aligned_inputs_plan.py MATH")
    print(json.dumps(audit.source_plan(Path(sys.argv[1]).resolve()), indent=2, sort_keys=True))
