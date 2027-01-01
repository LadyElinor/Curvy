"""Reproduce the scalar audit with the upstream compiler, outside both libraries."""

import hashlib
import itertools
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from check import HERE, LEAN, MANIFEST, PIN, require, run, source_check

ROOT = "lean/OAI/NumberTheory/Langlands/"
FILES = """
ArithmeticIntersections/ArtinClosure ArithmeticIntersections/ArtinCompare
ArithmeticIntersections/ArtinComparison/ArtinAPI ArithmeticIntersections/ModeWave
ArtinAPI ArtinClosure ArtinImpl Deduction EulerAnalytic EulerData/LFuncDefs
Explicit/Recurrence Explicit/SpectralDefs Explicit/Uniqueness Explicit/Uniqueness/UniquenessAPI
ExplicitData/AnalyticDefs ExplicitData/ExplicitDefs FiniteArtinClosure FiniteHecke
FrequencyBound/Frequency FundamentalCurve/HaveRegClosure FundamentalCurve/Reg/Absolute
FundamentalCurve/Reg/Finish FundamentalCurve/Tower/Calibration FundamentalCurve/Wave/Basic
FundamentalCurve/Wave/Freq FundamentalCurve/Wave/Spectral PrimeDefs
""".split()
THEOREMS = ["Calibration." + s for s in
            ["defect", "calibrated_iff", "shift", "refinement", "noImpulse"]]


def sources(repo):
    def git(*args):
        return run("git", "-C", repo, *args).strip()

    require(git("rev-parse", "HEAD") == PIN, "wrong revision")
    require(LEAN in run("lean", "--version"), "wrong compiler")
    manifest = repo / "lean/lake-manifest.json"
    require(hashlib.sha256(manifest.read_bytes()).hexdigest() == MANIFEST, "manifest")
    paths = [ROOT + f + ".lean" for f in FILES] + ["lean/lean-toolchain", "lean/lake-manifest.json"]
    folder = "preprints/The-arithmetic-tensor-curve-December-30-2026/"
    paths += [folder + p + ".tex" for p in
              ("guide/guide", "I/paper", "II/paper", "III/paper", "IV/paper")]
    blobs = {}
    for line in git("ls-tree", "-r", PIN, "--", *paths).splitlines():
        info, path = line.split("\t")
        blobs[path] = info.split()[2]
        source_check(repo / path, blobs[path])
    require(set(blobs) == set(paths), "missing source")
    return blobs


def controls():
    # Purely finite probes. Coordinates are origin, +log(4), -log(4), +log(6), -log(6).
    # Divide by log 2 and double. A unit coefficient belongs to each orientation.
    rows = list(itertools.product(range(-1, 2), repeat=5))
    wave = lambda f: f[1] + f[2]
    paper = lambda f: -f[1] - f[2]
    mutants = [lambda f: wave(f), lambda f: -2*f[1], lambda f: 2*paper(f),
               lambda f: paper(f) - f[3] - f[4]]
    require(all(paper(f) == -wave(f) for f in rows), "sign")
    require(all(any(m(f) != paper(f) for f in rows) for m in mutants), "mutant survived")
    require(all(-2*f[1] == paper(f) for f in rows if f[1] == f[2]), "even control")
    for c in [-3, -1, 1, 3]:
        shifted = lambda f: wave(f) + c*f[0]
        require(all((shifted(f) == wave(f)) == (f[0] == 0) for f in rows), "origin")
    # Verify cancellation for signed, growing and repeated ratios on exact integers.
    for ratios in itertools.product([-3, -1, 1, 2], repeat=3):
        seq = [sum((j+1)*r**n for j, r in enumerate(ratios)) for n in range(7)]
        seq[0] += 5
        expected = 5
        for r in ratios:
            seq = [y - r*x for x, y in zip(seq, seq[1:])]
            expected *= -r
        require(seq == [expected, 0, 0, 0] and expected != 0, "filter")
    require([0**n for n in range(4)] == [1, 0, 0, 0], "zero ratio counterexample")
    return {"samples": len(rows), "mutants": len(mutants), "ratio_triples": 64}


def proof_checks(tmp):
    os.environ["LEAN_PATH"] = str(tmp)
    lean = ["lean", "-DwarningAsError=true"]
    scanner = tmp / "paths"
    run(*lean, "-o", tmp/"Paths.olean", "-c", tmp/"Paths.c", "Paths.lean")
    run("leanc", "-O2", "-o", scanner, tmp/"Paths.c")
    run(*lean, "-o", tmp/"Calibration.olean", "Calibration.lean")
    probe = tmp/"Probe.lean"
    names = THEOREMS + ["main"]
    probe.write_text("import Calibration\nimport Paths\n" +
                     "".join(f"#print axioms {n}\n" for n in names))
    report = run(*lean, probe).splitlines()
    require(report == [f"'{n}' depends on axioms: [propext, Classical.choice, Quot.sound]"
                       for n in names], report)
    for mod in ["Calibration", "Paths"]:
        p = subprocess.run(["leanchecker", "-v", mod], cwd=HERE, text=True,
                           check=True, capture_output=True)
        require("replaying " + mod in p.stdout + p.stderr, "no replay")
    fixture = tmp/"Fixture.lean"
    fixture.write_text("""module
public import Init
public def Claim := True
private theorem hidden : True := True.intro
public theorem exposed : Claim := hidden
public theorem bystander : True := trivial
""")
    subprocess.run([*lean, "-o", "Fixture.olean", "Fixture.lean"], cwd=tmp, check=True)
    result = run(scanner, "Fixture", "exposed", "Claim", "bystander", "True.intro")
    require(result.splitlines() == [
        "exposed declarations=5 axioms=#[]", "exposed -type-> Claim",
        "unreached bystander", "exposed -body-> _private.Fixture.0.hidden -body-> True.intro"
    ], result)
    for args, reason in [(("absent",), "missing constant"), (("exposed", "absent"), "missing constant"),
                         (("Claim",), "expected a theorem")]:
        p = subprocess.run([scanner, "Fixture", *args], text=True, capture_output=True)
        require(p.returncode != 0 and reason in p.stderr, args)
    results = [run(scanner, "Calibration", name, "Calibration.defect", "Calibration.shift")
               .splitlines() for name in THEOREMS]
    for i in [1, 3]:
        require(results[i][1:] == [THEOREMS[i] + " -body-> Calibration.defect",
                                   "unreached Calibration.shift"], results[i])
    return {"axiom_reports": report, "paths": results, "fixture": result.splitlines()}


if __name__ == "__main__":
    require(len(sys.argv) == 2, "usage: python3 calibration.py /path/to/math")
    with tempfile.TemporaryDirectory() as work:
        print(json.dumps({"source": PIN, "compiler": LEAN,
                          "inspected_blobs": sources(Path(sys.argv[1]).resolve()),
                          "controls": controls(), **proof_checks(Path(work))},
                         indent=2, sort_keys=True))
