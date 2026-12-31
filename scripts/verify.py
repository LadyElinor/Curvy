"""Run Curvy's local checks, stopping at the first failure."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
CONTROLS = (
    "adelic_shells", "arithmetic_geometry", "cohomology", "companions", "compatibility",
    "class_character", "cubic_twist", "finite_field_curve", "four_faces", "frobenius", "gluing", "guinand_weil",
    "hecke_completion", "height_trace", "independent_towers", "jet", "joint_determinant", "layers", "lifts", "local_limit", "local_x", "moebius",
    "order_transfer", "prime_gas", "prime_orders", "prime_window", "probability_gluing", "regular", "resolution", "residue_bridge",
    "return_classes", "specialization", "spectral_triple", "spectral_receipts",
)
ROOT_REPLAY = """import LeanChecker
#eval do Lean.initSearchPath (← Lean.findSysroot); replayFromImports `Curvy
"""


def run(*args, source=None):
    print("+", *args, flush=True)
    subprocess.run(args, cwd=ROOT, check=True, input=source, text=True)


def replay(module):
    run("lake", "env", "leanchecker", "-v", module)
    print(f"PASS replay {module}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", action="store_true", help="also replay each module separately")
    args = parser.parse_args()
    if not __debug__:
        parser.error("Run without -O to keep assertions enabled")

    # Optional bounded parallel replay: every identical per-module command
    # must succeed before the root replay. Default remains serial.
    try:
        replay_jobs = int(os.environ.get("CURVY_REPLAY_JOBS", "1"))
    except ValueError:
        parser.error("CURVY_REPLAY_JOBS must be an integer from 1 to 4")
    if not 1 <= replay_jobs <= 4:
        parser.error("CURVY_REPLAY_JOBS must be an integer from 1 to 4")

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
        modules = [".".join(path.relative_to(ROOT).with_suffix("").parts)
                   for path in sorted((ROOT / "Curvy").rglob("*.lean"))]
        if replay_jobs == 1:
            for module in modules:
                replay(module)
        else:
            # Iterating results propagates every worker exception; root replay
            # is never reached if a module fails.
            with ThreadPoolExecutor(max_workers=replay_jobs) as pool:
                for _ in pool.map(replay, modules):
                    pass
        run("lake", "env", "lean", "--stdin", source=ROOT_REPLAY)
        print(f"PASS replay: {len(modules)} modules and Curvy root", flush=True)


if __name__ == "__main__":
    main()
