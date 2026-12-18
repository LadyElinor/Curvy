"""Run Curvy's local checks, stopping at the first failure."""

import argparse
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
CONTROLS = (
    "arithmetic_geometry", "cohomology", "companions", "compatibility", "four_faces", "gluing",
    "independent_towers", "jet", "joint_determinant", "layers", "lifts", "local_x", "moebius",
    "prime_gas", "prime_orders", "prime_window", "resolution",
    "return_classes", "specialization",
)
ROOT_REPLAY = """import LeanChecker
#eval do Lean.initSearchPath (← Lean.findSysroot); replayFromImports `Curvy
"""


def run(*args, source=None):
    print("+", *args, flush=True)
    subprocess.run(args, cwd=ROOT, check=True, input=source, text=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", action="store_true", help="also replay each module separately")
    args = parser.parse_args()
    if not __debug__:
        parser.error("Run without -O to keep assertions enabled")

    for name in CONTROLS:
        script = f"scripts/check_{name}.py"
        run(sys.executable, script)
        # Regression test: a disabled assert must never yield a successful check.
        result = subprocess.run([sys.executable, "-O", script], cwd=ROOT,
                                capture_output=True, text=True)
        if (result.returncode == 0 or "PASS" in result.stdout
                or "Run without -O" not in result.stderr):
            raise SystemExit(f"{script} did not refuse optimization as expected")

    run("lake", "build")
    run("lake", "env", "lean", "scripts/audit_all.lean")
    for report in sorted((ROOT / "scripts").glob("audit_*.lean")):
        if report.name == "audit_all.lean":
            continue
        run("lake", "env", "lean", str(report.relative_to(ROOT)))

    if args.replay:
        for path in sorted((ROOT / "Curvy").rglob("*.lean")):
            module = ".".join(path.relative_to(ROOT).with_suffix("").parts)
            run("lake", "env", "leanchecker", "-v", module)
        run("lake", "env", "lean", "--stdin", source=ROOT_REPLAY)


if __name__ == "__main__":
    main()
