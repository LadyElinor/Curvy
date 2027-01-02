"""Verify the combined OAI source closure behind the phase and zeta readout."""
import json
from pathlib import Path
import sys

import slice as audit

audit.ROOTS = [audit.A + name for name in (
    "ModesClosure", "Tape.Label.Phase.Height",
    "HaveTapeTransfer.ClosureTransfer", "IsSpectrum.ZetaMass",
)]

if __name__ == "__main__":
    audit.require(len(sys.argv) == 2, "usage: zeta_mass_plan.py MATH")
    print(json.dumps(audit.source_plan(Path(sys.argv[1]).resolve()), sort_keys=True, indent=2))
