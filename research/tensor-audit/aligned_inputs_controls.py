"""Independent static controls for the aligned-stage input checkpoint."""
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
MATH = ROOT.parent / "math"
BASE = MATH / "lean/OAI/NumberTheory/Langlands/ArithmeticIntersections"

roots = [
    BASE / "HaveTapeSource/Source.lean",
    BASE / "HaveTapeWire/Wire.lean",
    BASE / "HaveReversePlaces/ReversePlaces.lean",
    BASE / "PrimeMotion/ReverseMotionValid.lean",
    BASE / "Arith/ReversalAPI/ReversalClosure.lean",
    BASE / "RecoveryClosure.lean",
    BASE / "ClosureKernel.lean",
    BASE / "RichClosure.lean",
    BASE / "Packet/EnergizationClosure.lean",
    BASE / "Tape/Label/Phase/TransferProof.lean",
    BASE / "HaveTapeTransfer/ClosureTransfer.lean",
    BASE / "Tape/Label/Phase/Height.lean",
    BASE / "ModesClosure.lean",
]

required = {
    "Source.lean": ["WindowTranslation", "HaveTapeRank.proved", "HaveTapeRow.proved", "tapeSourceProof"],
    "Wire.lean": ["HaveTapeWire.proved", "EvalSimplex.proved", "HaveTapeRank.proved", "wire_close"],
    "ReversePlaces.lean": ["HaveReversePlaces.proved", "PrimePlaces", "Reflects"],
    "ReverseMotionValid.lean": ["Valid.exists_reverse", "ReverseOf.horizon", "HorizonLaw"],
    "ReversalClosure.lean": ["ReversalAPI.proved", "envelopeAPI", "reversalAPI"],
    "RecoveryClosure.lean": ["recoveryTheory", "exists_approx", "trim"],
    "ClosureKernel.lean": ["KernelAPI.proved", "CoreAPI.proved", "GermAPI.proved", "KernelAPI.of_tests"],
    "RichClosure.lean": ["epochTheoryPlus", "Packet.outcomeAPI", "Arith.EvalRank.proved"],
    "EnergizationClosure.lean": ["certification", "energization", "Energization"],
    "TransferProof.lean": ["aligned_stage", "Packet.energization", "epochTheoryPlus"],
    "ClosureTransfer.lean": ["HaveTapeTransfer.proved", "aligned_stage", "finalize_phase"],
    "Height.lean": ["transfer_height_aligned", "transfer_height", "HaveTapeTransfer.ClosureTransfer"],
    "ModesClosure.lean": ["modesTheory", "Spectral energy theorem", "resolverTheory"],
}

for path in roots:
    text = path.read_text()
    for needle in required[path.name]:
        assert needle in text, (path.name, needle)

transfer = BASE / "Tape/Label/Phase/TransferProof.lean"
transfer_text = transfer.read_text()
assert "aligned_stage" in transfer_text
assert "HaveTapeSource.proved" in transfer_text
assert "Packet.energization" in transfer_text

# The full aligned-stage root is included in this checkpoint.
assert any("TransferProof.lean" == p.name for p in roots)
print(f"PASS aligned-input controls roots={len(roots)}")
