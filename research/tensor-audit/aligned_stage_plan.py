"""Pinned source closure for the aligned stage; no compiled-proof claim."""
import json
import sys
from pathlib import Path
import slice as audit

A = audit.A
audit.ROOTS = [
    A + "HaveTapeTransfer.ClosureTransfer",
    A + "Tape.Label.Phase.TransferProof",
    A + "HaveTapeRank.Rank",
    A + "HaveTapeRow.Row",
    A + "HaveTapeSource.Source",
    A + "HaveTapeWire.Wire",
    A + "HaveReversePlaces.ReversePlaces",
    A + "Arith.ReversalAPI.ReversalClosure",
    A + "RichClosure",
    A + "Packet.EnergizationClosure",
    A + "ClosureKernel",
    A + "RecoveryClosure",
    A + "PrimeMotion.ReverseMotionValid",
]

if __name__ == "__main__":
    audit.require(len(sys.argv) == 2, "usage: aligned_stage_plan.py MATH")
    print(json.dumps(audit.source_plan(Path(sys.argv[1]).resolve()), indent=2, sort_keys=True))
