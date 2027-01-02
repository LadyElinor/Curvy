"""Independent static controls for the aligned-stage input checkpoint."""
import json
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

required["TransferProof.lean"].append("HaveTapeSource.proved")
required["ModesClosure.lean"].extend(["theorem modesTheory : ModesTheory", "let := signedTheory"])


def check(sources):
    if set(sources) != set(required):
        raise ValueError("root mismatch")
    for name, needles in required.items():
        for needle in needles:
            if needle not in sources[name]:
                raise ValueError((name, needle))


here = Path(__file__).parent
receipt = json.loads((here / "aligned-input-receipt.json").read_text())
probe = (here / "AlignedInputsAxioms.lean").read_text().splitlines()
imports = [line.split()[-1] for line in probe if line.startswith("public import ")]
modules = [".".join(p.relative_to(MATH / "lean").with_suffix("").parts) for p in roots]
if len(set(modules)) != 13 or modules != receipt["roots"] or modules != imports:
    raise ValueError("probe, receipt and source roots disagree")

sources = {p.name: p.read_text() for p in roots}
check(sources)
count = 0
for name, needles in required.items():
    for needle in needles:
        mutant = sources | {name: sources[name].replace(needle, " ")}
        try:
            check(mutant)
        except ValueError:
            count += 1
        else:
            raise RuntimeError(("accepted missing marker", name, needle))
print(f"PASS aligned-input controls roots={len(roots)} rejected={count}")
