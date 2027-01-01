"""Prepare and audit a small exact-source upstream slice, outside Curvy's Lake library."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

from check import HERE, L, LEAN, MANIFEST, PIN, closure, graph, require, source_check

ROOTS = [L + x for x in ("Explicit.Recurrence", "Explicit.Uniqueness",
                        "FundamentalCurve.Wave.Spectral", "ArithmeticIntersections.ModeSpectral")]
E = L + "Explicit."
A = L + "ArithmeticIntersections."
M = "d13f23b723b8a846827a245b89c10fc7d3f11612"
MODULES = ["RecurrenceBridge", "ModeBridge", "ShiftControl"]
AXIOMS = [E + x for x in ("recurrence", "returns", "returns_phase", "returns_series",
                           "uniqueness")] + [A + "IsSpectrum.modeWave_isSpectral"]
AXIOMS += ["CurvyAudit." + x for x in
           ("positiveAgreement", "noPointShift", "notSpectralOfShift",
            "modePositiveAgreement", "modeNoPointShift",
            "shiftedPositive", "shiftedCounterexample", "shiftedNotSpectral")]
ALLOWED = ["propext", "Classical.choice", "Quot.sound"]
# Opt-in exact-module mode for larger slices. The replay function and
# axiom declarations are unchanged; historical drivers keep the CLI mode.
EXACT_REPLAY = False
MODULE_PROBE = False
PROGRESS = False
REPLAY = [E + "Returns", *ROOTS, *MODULES]
QUERIES = [
    (E + "Recurrence", E + "recurrence", E + "returns", E + "returns_phase",
     E + "returns_series", E + "IsSpectral", L + "ExplicitData.IsAnalytic",
     E + "HasDiscrepancy"),
    (E + "Uniqueness", E + "uniqueness", E + "recurrence", E + "returns",
     E + "IsSpectral", L + "ExplicitData.IsAnalytic", E + "Recurrence.eq"),
    ("RecurrenceBridge", "CurvyAudit.notSpectralOfShift", "CurvyAudit.positiveAgreement",
     E + "recurrence", E + "returns", E + "IsSpectral", L + "ExplicitData.IsAnalytic"),
    ("ModeBridge", "CurvyAudit.modeNoPointShift", "CurvyAudit.noPointShift",
     "CurvyAudit.positiveAgreement", A + "IsSpectrum.modeWave_isSpectral",
     A + "IsSpectrum", E + "recurrence", L + "ExplicitData.IsAnalytic"),
]
CONFIG = (
    "import Lake\nopen Lake DSL\npackage OAI where\n  fixedToolchain := true\n"
    "  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`warningAsError, true⟩]\n"
    f'require mathlib from git "https://github.com/leanprover-community/mathlib4.git" @ "{M}"\n'
    "lean_lib OAI\n"
)


def run(*args, cwd=HERE, env=None):
    return subprocess.check_output(args, cwd=cwd, text=True, env=env)


def source_plan(repo):
    require(run("git", "-C", repo, "rev-parse", "HEAD").strip() == PIN, "wrong upstream head")
    require(LEAN in run("lean", "--version"), "wrong compiler")
    require(hashlib.sha256((repo / "lean/lake-manifest.json").read_bytes()).hexdigest()
            == MANIFEST, "wrong upstream manifest")
    env = dict(os.environ)
    env.pop("LEAN_PATH", None)
    rows = run("lean", "-DwarningAsError=true", "--run", HERE/"Headers.lean",
               repo/"lean", *ROOTS, env=env)
    g = graph(rows)
    require(set(g) == set().union(*(set(closure(g, r)) for r in ROOTS)), "extra import")
    external = sorted({n for cs in g.values() for n in cs if n not in g})
    require(all(n.split(".")[0] in {"Init", "Lean", "Std", "Mathlib"} for n in external),
            "additional external package needed")
    paths = ["lean/" + n.replace(".", "/") + ".lean" for n in g]
    blobs = {}
    for row in run("git", "-C", repo, "ls-tree", "-r", PIN, "--", *paths).splitlines():
        info, path = row.split("\t")
        blobs[path] = info.split()[2]
        source_check(repo/path, blobs[path])
    require(set(blobs) == set(paths), "missing import files")
    return {"source": PIN, "compiler": LEAN, "manifest_sha256": MANIFEST,
            "roots": {r: len(closure(g, r)) for r in ROOTS}, "source_blobs": blobs,
            "external": external}


def fetch(pkg, base):
    path = base/pkg["name"]
    if not path.exists():
        path.mkdir()
        run("git", "init", "-q", cwd=path)
        run("git", "remote", "add", "origin", pkg["url"], cwd=path)
        run("git", "fetch", "--depth=1", "--filter=blob:none",
            "origin", pkg["rev"], cwd=path)
        run("git", "checkout", "-q", "--detach", "FETCH_HEAD", cwd=path)
    require(run("git", "rev-parse", "HEAD", cwd=path).strip() == pkg["rev"],
            "wrong package revision " + pkg["name"])
    require(not run("git", "status", "--porcelain", "--untracked-files=no", cwd=path).strip(),
            "modified dependency " + pkg["name"])


def setup(repo, build, plan):
    # Only a new directory may be configured. No edits to the supplied checkout.
    build.mkdir()
    base = build/".lake/packages"
    base.mkdir(parents=True)
    manifest = json.loads((repo/"lean/lake-manifest.json").read_text())
    pkg = next(p for p in manifest["packages"] if p["name"] == "mathlib")
    require(pkg["rev"] == M, "unexpected mathlib")
    fetch(pkg, base)
    deps = json.loads((base/"mathlib/lake-manifest.json").read_text())["packages"]
    names = {"mathlib"}
    for p in deps:
        require(any(q["name"] == p["name"] and q["rev"] == p["rev"]
                    for q in manifest["packages"]), "mathlib manifest differs")
        names.add(p["name"])
    manifest["packages"] = [p for p in manifest["packages"] if p["name"] in names]
    for p in manifest["packages"]:
        fetch(p, base)
    (build/"lakefile.lean").write_text(CONFIG)
    (build/"lake-manifest.json").write_text(json.dumps(manifest, indent=2))
    (build/"lean-toolchain").write_text("leanprover/lean4:v4.34.1\n")
    for p in plan["source_blobs"]:
        dest = build/p.removeprefix("lean/")
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(repo/p, dest)
    print("Prepared", build, file=sys.stderr)


def audit(repo, build, plan):
    manifest = json.loads((repo/"lean/lake-manifest.json").read_text())["packages"]
    deps = json.loads((build/".lake/packages/mathlib/lake-manifest.json").read_text())["packages"]
    expected = {"mathlib"} | {p["name"] for p in deps}
    for p in deps:
        require(any(q["name"] == p["name"] and q["rev"] == p["rev"] for q in manifest),
                "mathlib manifest differs")
    actual = json.loads((build/"lake-manifest.json").read_text())["packages"]
    require(actual == [p for p in manifest if p["name"] in expected], "changed slice manifest")
    require((build/"lakefile.lean").read_text() == CONFIG, "wrong slice configuration")
    for p in actual:
        require((build/".lake/packages"/p["name"]).is_dir(), "missing package")
        fetch(p, build/".lake/packages")
    for p, oid in plan["source_blobs"].items():
        source_check(build/p.removeprefix("lean/"), oid)
    # These commands reuse the pinned cache, where present. No own proof is loaded from it.
    ext = [x for x in plan["external"] if x.startswith("Mathlib.")]
    subprocess.run(["lake", "exe", "cache", "get", *ext], cwd=build, check=True, stdout=sys.stderr)
    subprocess.run(["lake", "build", *("+" + x for x in ROOTS)], cwd=build, check=True, stdout=sys.stderr)
    env = dict(os.environ, LEAN_PATH=run("lake", "env", "printenv", "LEAN_PATH", cwd=build).strip())
    for m in MODULES:
        shutil.copyfile(HERE/(m+".lean"), build/(m+".lean"))
        run("lean", "-DautoImplicit=false", "-DwarningAsError=true", "-o",
            build/".lake/build/lib/lean"/(m+".olean"), m+".lean", cwd=build, env=env)
    probe = build/"SliceAudit.lean"
    probe.write_text(("module\n" if MODULE_PROBE else "")
                     + "".join("import "+m+"\n" for m in MODULES + ROOTS + [E+"Returns"])
                     + "".join("#print axioms "+t+"\n" for t in AXIOMS))
    report = run("lean", "-DwarningAsError=true", probe.name, cwd=build, env=env)
    rows = re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]", report)
    require([n for n, _ in rows] == AXIOMS, report)
    require(all([x.strip() for x in r.split(",")] == ALLOWED for _, r in rows), report)
    if PROGRESS:
        print(report, file=sys.stderr, flush=True)
    for m in REPLAY:
        if EXACT_REPLAY:
            # This is the compiler distribution's replayFromImports, the
            # same function invoked by leanchecker -v for each exact module.
            result = run("lean", "-DwarningAsError=true",
                         HERE/"ReplayExact.lean", cwd=build,
                         env=dict(env, CURVY_EXACT_REPLAY=m))
            require(result.splitlines() == ["PASS replay "+m], result)
        else:
            r = subprocess.run(["leanchecker", "-v", m], cwd=build, env=env,
                               capture_output=True, text=True, check=True)
            require("replaying "+m in r.stdout+r.stderr, "no replay "+m)
        if PROGRESS:
            print("PASS replay "+m, file=sys.stderr, flush=True)
    paths = {}
    for module, name, *targets in QUERIES:
        p = run("lean", "-DwarningAsError=true", "--run", HERE/"Paths.lean",
                module, name, *targets, cwd=build, env=env).splitlines()
        require(len(p) == len(targets)+1 and p[0].endswith("axioms=#[propext, Classical.choice, Quot.sound]"), p)
        for line, t in zip(p[1:], targets):
            require(line.startswith(name+" -body-> ") and line.endswith(t), line)
        paths[name] = p
        if PROGRESS:
            print("PASS paths "+name, file=sys.stderr, flush=True)
    return {**plan, "package_revisions": {p["name"]: p["rev"] for p in actual},
            "axioms": {n: ALLOWED for n in AXIOMS}, "replayed": REPLAY,
            "paths": paths}


def main():
    require(len(sys.argv) in (3, 4), "usage: slice.py plan MATH | setup MATH BUILD | audit MATH BUILD")
    mode = sys.argv[1]
    repo = Path(sys.argv[2]).resolve()
    plan = source_plan(repo)
    if mode == "plan":
        require(len(sys.argv) == 3, "plan takes one checkout")
        result = plan
    else:
        require(len(sys.argv) == 4 and mode in ("setup", "audit"), "unknown command")
        build = Path(sys.argv[3]).resolve()
        require(build != repo and repo not in build.parents, "use isolated build directory")
        if mode == "setup":
            setup(repo, build, plan)
            result = plan
        else:
            result = audit(repo, build, plan)
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
