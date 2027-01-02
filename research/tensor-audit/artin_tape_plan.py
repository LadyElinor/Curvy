"""Pinned closures for the tape audit. The last root is source only."""
from pathlib import Path
import json
import sys
import slice as audit

imports = [s.split()[1] for s in (Path(__file__).parent / "ArtinTape.lean").read_text().splitlines()
           if s.startswith("import ")]
audit.ROOTS = imports + [audit.L + "FundamentalCurve.LevelClosureArtin"]

if __name__ == "__main__":
    audit.require(len(sys.argv) == 2, "usage: artin_tape_plan.py MATH")
    print(json.dumps(audit.source_plan(Path(sys.argv[1]).resolve()), sort_keys=True, indent=2))
