"""Check the pinned source list or test the classical RH interface under Lean 4.34.1.

The default is a static source check. --reduction and --full additionally use
already built Lean modules on LEAN_PATH. They never import the challenge file.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess

COMMIT = "0a7d702ba75db81ba09de7600adeefcd637588c1"
MATHLIB = "d13f23b723b8a846827a245b89c10fc7d3f11612"
DIGEST = "f2c84b29261946e68a134b183a68e1f453d56ed0c3fe66ccd16bfb028f26cf85"
NS = "OAI.NumberTheory.ExtendedRiemannHypothesis"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
IMPORT = re.compile(r"^(?:public |meta |public meta )?import (?:all )?([\w.]+)", re.M)
CONTRACT = """example : RiemannHypothesis ↔
  ∀ s : ℂ, riemannZeta s = 0 → (¬ ∃ n : ℕ, s = -2 * (n + 1)) → s ≠ 1 → s.re = 1/2 :=
  Iff.rfl
"""


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def source_check(root):
    """Fingerprint the tracked source bytes, independently of build outputs."""
    require((root / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.34.1",
            "wrong Lean release")
    packages = json.loads((root / "lake-manifest.json").read_text())["packages"]
    require([p["rev"] for p in packages if p["name"] == "mathlib"] == [MATHLIB],
            "wrong Mathlib revision")
    config = json.loads((root / "ComparatorChallenges/ExtendedRiemannHypothesis.json").read_text())
    require(set(config["permitted_axioms"]) == ALLOWED, "unexpected axiom policy")
    require(NS + ".riemannHypothesis" in config["theorem_names"], "missing target")
    entries = {}
    todo = [NS + ".Main"]
    while todo:
        name = todo.pop()
        if name in entries or not name.startswith("OAI."):
            continue
        path = name.replace(".", "/") + ".lean"
        data = (root / path).read_bytes()
        digest = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
        entries[name] = f"{digest}  lean/{path}\n"
        todo.extend(IMPORT.findall(data.decode()))
    digest = hashlib.sha256("".join(entries[n] for n in sorted(entries)).encode()).hexdigest()
    require(digest == DIGEST, f"source fingerprint mismatch: {digest}")
    print(f"{len(entries)} OAI sources match the import scan at {COMMIT}")


def run_lean(full):
    version = subprocess.check_output(["lean", "--version"], text=True)
    require("version 4.34.1," in version, "use the external Lean 4.34.1 environment")
    target = NS + ".Main" if full else NS + ".Comparison.CriticalLine"
    proof = ("theorem checkedRH : _root_.RiemannHypothesis :=\n"
             "  OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis") if full else """
theorem checkedRH (a : Primes.PrimeTarget) (b : HasDigitPrimes)
    (c : ArithmeticBound) (d : GainLowerBound) : _root_.RiemannHypothesis :=
  CriticalLine.riemannHypothesis (critical_line_of_comparison a b c d)
"""
    src = f"import {target}\nopen {NS}\n{CONTRACT}\n{proof}\n#print axioms checkedRH\n"
    log = subprocess.run(["lean", "--stdin"], input=src, text=True,
                         stdout=subprocess.PIPE, check=True).stdout
    print(log)
    match = re.search(r"'checkedRH' depends on axioms: \[([^\]]+)\]", log)
    require(match and {x.strip() for x in match[1].split(",")} <= ALLOWED,
            "could not confirm allowed axioms")
    for mod in dict.fromkeys([NS + ".Rational", NS + ".Comparison.CriticalLine", target]):
        subprocess.run(["leanchecker", "-v", mod], check=True)
    print("Target checked against built imports." if full else
          "Conditional reduction only. All four arithmetic inputs remain hypotheses.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lean_root", type=Path, help="openai/math checkout's lean directory")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--reduction", action="store_true")
    mode.add_argument("--full", action="store_true")
    args = parser.parse_args()
    source_check(args.lean_root)
    if args.reduction or args.full:
        run_lean(args.full)
    else:
        print("Source check only. No proof checked.")
