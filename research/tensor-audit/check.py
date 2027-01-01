"""Audit a pinned source graph. No upstream theorem is loaded or compiled."""

import collections
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PIN = "a2bbc6fd79ca59f967fa6599169d1e688ca75185"
LEAN = "5045d0056413266e57c625dcd7c365b10e377c52"
MANIFEST = "b0848e3682e0e50761a717d4ea92a40321db8d695a22d3790b3e8b8b13814168"
L = "OAI.NumberTheory.Langlands."
T = L + "FundamentalCurve.Tower."
R = "OAI.NumberTheory.ExtendedRiemannHypothesis."
ROOTS = {
    "ordinary": R + "Main",
    "extended": R + "FormalConjectures",
    "hecke": L + "Challenges.HeckeRiemannHypothesis",
    "count": T + "CountingZeros",
    "harmonic": T + "Harmonic",
    "package": T + "SpectralPackage",
    "strip": L + "HeckeLFunctions.ZerosAndOpenStrip",
}


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def run(*cmd):
    return subprocess.check_output(cmd, cwd=HERE, text=True)


def local(m):
    return m == "OAI" or m.startswith("OAI.")


def graph(rows):
    result = {}
    for row in rows.splitlines():
        m, *children = row.split("\t")
        require(m not in result and local(m), m)
        result[m] = set(children)
    for children in result.values():
        for child in children:
            require(not local(child) or child in result, "missing " + child)
    return result


def closure(g, root):
    queue = collections.deque([root])
    parent = {root: None}
    while queue:
        m = queue.popleft()
        for x in sorted(g[m]):
            if x in g and x not in parent:
                parent[x] = m
                queue.append(x)
    return parent


def source_check(path, expected):
    data = path.read_bytes()
    oid = hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()
    require(oid == expected, "source mismatch " + str(path))


def controls(scanner, tmp):
    # Exercise shared leaves, nested comments, modifiers and a string in the body.
    p = tmp / "OAI"
    p.mkdir()
    (p / "A.lean").write_text('module\n/- /- import OAI.Ghost -/ -/\n'
                              'public import OAI.B\nmeta import OAI.C\n'
                              'def test := "import OAI.Ghost"\n')
    (p / "B.lean").write_text('import Mathlib\n')
    (p / "C.lean").write_text('import Mathlib\n')
    g = graph(run(scanner, tmp, "OAI.A"))
    require(g == {"OAI.A": {"Init", "OAI.B", "OAI.C"},
                  "OAI.B": {"Init", "Mathlib"}, "OAI.C": {"Init", "Mathlib"}}, g)
    require(set(closure(g, "OAI.B")).isdisjoint(closure(g, "OAI.C")), "leaf")
    g["OAI.B"].add("OAI.C")
    require("OAI.C" in closure(g, "OAI.B"), "injected edge")
    for bad in ["OAI.A\tOAI.B\n", "OAI.A\nOAI.A\n"]:
        try:
            graph(bad)
        except ValueError:
            continue
        raise ValueError("accepted incomplete or duplicate graph")
    source = p / "C.lean"
    oid = run("git", "hash-object", source).strip()
    source_check(source, oid)
    source.write_text("import OAI.B\n")
    try:
        source_check(source, oid)
    except ValueError:
        pass
    else:
        raise ValueError("accepted changed source")
    source.unlink()
    require(subprocess.run([scanner, tmp, "OAI.A"], capture_output=True).returncode != 0,
            "accepted absent source")


def audit(repo, scanner):
    def git(*args):
        return run("git", "-C", repo, *args)

    require(git("rev-parse", "HEAD").strip() == PIN, "wrong revision")
    root = repo / "lean"
    require(hashlib.sha256((root / "lake-manifest.json").read_bytes()).hexdigest()
            == MANIFEST, "wrong manifest")
    require((root / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.34.1",
            "wrong toolchain")
    for label, key in [("Extended", "extended"), ("Hecke", "hecke")]:
        rel = f"ComparatorChallenges/{label}RiemannHypothesis.json"
        source_check(root / rel, git("rev-parse", PIN + ":lean/" + rel).strip())
        cfg = json.loads((root / rel).read_text())
        require(cfg["solution_module"] == ROOTS[key], "unexpected solution")
        require(sorted(cfg["permitted_axioms"]) ==
                ["Classical.choice", "Quot.sound", "propext"], "changed allowlist")
    rows = run(scanner, root, *ROOTS.values())
    g = graph(rows)
    # Verify reached files against Git objects, including unstaged worktree changes.
    blobs = {}
    for line in git("-c", "core.quotePath=false", "ls-tree", "-r", PIN, "lean/OAI").splitlines():
        info, path = line.split("\t", 1)
        blobs[path] = info.split()[2]
    for m in g:
        path = "lean/" + m.replace(".", "/") + ".lean"
        source_check(repo / path, blobs[path])
    trees = {k: closure(g, m) for k, m in ROOTS.items()}
    require(set(g) == set().union(*trees.values()), "extra modules")
    leaves = {k: {y for m in t for y in g[m] if y not in g} for k, t in trees.items()}
    report = {"revision": PIN, "header_rows_sha256": hashlib.sha256(rows.encode()).hexdigest(),
              "union": len(g), "roots": ROOTS}
    report["closures"] = {
        k: dict(modules=len(t), external_names=len(leaves[k]),
                internal_edges=sum(len(g[m] & g.keys()) for m in t),
                includes=sorted(j for j, v in ROOTS.items() if v in t))
        for k, t in trees.items()}
    report["overlap_with_hecke"] = {
        k: [len(t.keys() & trees["hecke"].keys()), len(leaves[k] & leaves["hecke"])]
        for k, t in trees.items()}
    report["paths_from_hecke"] = {}
    for end in [ROOTS["package"], ROOTS["harmonic"],
                L + "ArithmeticIntersections.ArtinClosure", L + "FiniteArtinClosure"]:
        path = []
        m = end
        while m:
            path.append(m)
            m = trees["hecke"][m]
        report["paths_from_hecke"][end] = path[::-1]
    return report


def main():
    require(len(sys.argv) == 2, "usage: python3 check.py /path/to/math")
    repo = Path(sys.argv[1]).resolve()
    require(LEAN in run("lean", "--version"), "wrong Lean compiler")
    with tempfile.TemporaryDirectory() as work:
        tmp = Path(work)
        os.environ["LEAN_PATH"] = work
        scanner = tmp / "headers"
        run("lean", "-DwarningAsError=true", "-o", tmp/"Headers.olean",
            "-c", tmp/"Headers.c", "Headers.lean")
        run("leanc", "-O2", "-o", scanner, tmp/"Headers.c")
        probe = tmp/"Probe.lean"
        probe.write_text("import Headers\n#print axioms main\n")
        result = run("lean", "-DwarningAsError=true", probe).strip()
        require(result == "'main' depends on axioms: [propext, Classical.choice, Quot.sound]",
                result)
        print(result, file=sys.stderr)
        replay = subprocess.run(["leanchecker", "-v", "Headers"], check=True,
                                capture_output=True, text=True)
        require("replaying Headers" in replay.stdout + replay.stderr, "no replay receipt")
        controls(scanner, tmp)
        report = audit(repo, scanner)
        print(json.dumps(report, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
