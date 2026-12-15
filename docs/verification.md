# Verification record for the prime-window criterion

The [source commit](https://github.com/LadyElinor/Curvy/commit/c16eda9fbcf1396633649f1d0e310758b6b5b605) for [draft PR #1](https://github.com/LadyElinor/Curvy/pull/1) has Git tree `da314f2c24ce8beebe559cd003a4f2ba3c041823`. The follow-up changes only Markdown. The [previous record](https://github.com/LadyElinor/Curvy/blob/0bc80b40354ed0f2f20d3f574e36781e00008911/docs/verification.md) covers the four-face comparison.

## Scope and inputs

The build used Lean 4.36.0 at `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, [Mathlib `fc4f59e`](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) and Python 3.12.16 on Linux. The [manifest](../lake-manifest.json) and [toolchain](../lean-toolchain) are unchanged.

The clean export started with tree `7aa3d9d710d7bf5778b5ef6df35d9a17f3f4d202` and no Curvy build products. All nine dependency checkouts matched the pins and had clean tracked files. The only addition to this export was [the new Python control](../scripts/check_prime_window.py), included before running the suite and replays. All 262 file hashes matched the final source index. Lake built 187 components and the root without warnings.

| Check | Result |
| --- | --- |
| [Local suite](../scripts/verify.py) | All 12 Python controls passed and each refused `-O`. The clean build and the suite’s build both completed. |
| [Axiom and reachability audit](../scripts/audit_all.lean) | 3,973 declarations in 188 Curvy modules including the root. All modules are reachable. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. |
| Topic reports | All 21 passed, including the [window and shift report](../scripts/audit_prime_window.lean). The global audit checks all declarations. |
| Component kernel replays | 187 separate processes succeeded. The sorted names matched the complete module list, including all 16 additions. |
| Root kernel replay | `replayFromImports` succeeded for `Curvy` with its imports loaded. |

The [new comparisons](prime-window.md) cover 112 coarse shifts and their lifts, 3,483 factorial splits through 80 including empty products, 853 rational grid cells and 245 coprime triples through height 40. The Python control checks exact finite arithmetic. It does not numerically decide the logarithmic thresholds. The analytic implication and rounding inequalities are Lean theorems. Existence of arbitrarily late passing windows remains an assumption.

The new control also refused `-OO` and parsed with the Python 3.8 grammar. Seven separate in-memory mutations each caused a failed assertion. They altered the mark in the affine step, changed the refinement denominator, added an iteration, removed the first-cell clipping, omitted the last cell, inverted the row selection or omitted the determinant power. These mutations ran outside the ordinary suite. Python 3.8 itself was not run.

The existing [gluing control](../scripts/check_gluing.py) checked 488,518 six-label diagrams through total 256. The [four-face control](../scripts/check_four_faces.py) checked 375 pairs of product transitions, 38 determinant expansions and 20,404 endpoint pairs across 204 diagrams.

## Command log

For a fresh checkout, `lake exe cache get` followed by `python3 scripts/verify.py --replay` runs the same checks serially. The clean pass ran the suite and up to four replay processes in parallel after the Lake build. The selected output combines the final suite with the clean kernel replays. The commands below reproduce the checks in sequence from the candidate root. The list comparison is sensitive to both missing and duplicate names.

~~~bash
set -euo pipefail
logdir=$(mktemp -d)
python3 scripts/verify.py > "$logdir/verify.log" 2>&1
find Curvy -name '*.lean' | sed -e 's/\.lean$//' -e 's|/|.|g' | LC_ALL=C sort > "$logdir/modules"
lake env bash -ec 'xargs -n 1 -P 4 leanchecker -v' \
  < "$logdir/modules" > "$logdir/replay.log" 2>&1
diff -u "$logdir/modules" <(sed -n 's/^replaying //p' "$logdir/replay.log" | LC_ALL=C sort)
python3 -c 'import sys; sys.path.insert(0,"scripts"); import verify; verify.run("lake","env","lean","--stdin",source=verify.ROOT_REPLAY)' \
  >> "$logdir/replay.log" 2>&1
~~~

<details>
<summary>Recorded commands and selected output</summary>

~~~text
+ python3 scripts/check_arithmetic_geometry.py
+ python3 scripts/check_cohomology.py
+ python3 scripts/check_companions.py
+ python3 scripts/check_four_faces.py
PASS four faces: 375 block pairs, 38 full determinants, 204 diagrams, 20404 endpoint pairs
+ python3 scripts/check_gluing.py
+ python3 scripts/check_independent_towers.py
+ python3 scripts/check_joint_determinant.py
+ python3 scripts/check_moebius.py
+ python3 scripts/check_prime_window.py
PASS prime windows: 112 shifts, 3483 factorial splits, 853 cells, 245 triples
+ python3 scripts/check_resolution.py
+ python3 scripts/check_return_classes.py
+ python3 scripts/check_specialization.py
+ lake build
Build completed successfully (8012 jobs).
+ lake env lean scripts/audit_all.lean
Checked axiom dependencies of 3973 declarations in 188 Curvy modules
+ lake env lean scripts/audit_arithmetic_geometry.lean
+ lake env lean scripts/audit_cohomology.lean
+ lake env lean scripts/audit_companions.lean
+ lake env lean scripts/audit_counting.lean
+ lake env lean scripts/audit_distinct.lean
+ lake env lean scripts/audit_exterior.lean
+ lake env lean scripts/audit_four_faces.lean
+ lake env lean scripts/audit_geometry.lean
+ lake env lean scripts/audit_gluing.lean
+ lake env lean scripts/audit_growth.lean
+ lake env lean scripts/audit_independent_towers.lean
+ lake env lean scripts/audit_joint_determinant.lean
+ lake env lean scripts/audit_packet_trace.lean
+ lake env lean scripts/audit_prime_window.lean
+ lake env lean scripts/audit_resolution.lean
+ lake env lean scripts/audit_return_classes.lean
+ lake env lean scripts/audit_return_rigidity.lean
+ lake env lean scripts/audit_rh.lean
+ lake env lean scripts/audit_shared.lean
+ lake env lean scripts/audit_specialization.lean
+ lake env lean scripts/audit_spectral_tests.lean
'Curvy.PrimeWindow.rh_of_grid' depends on axioms: [propext, Classical.choice, Quot.sound]
Replayed 187 components
+ lake env lean --stdin
~~~

</details>

## Additional exhaustive check

The [previous six-label run](https://github.com/LadyElinor/Curvy/blob/c14d764a611ceee84a9f71e021fb43acfbe2f346/docs/verification.md#additional-exhaustive-check) also ran the record check on **every** six-label diagram through total 256. The search code is unchanged. This additional search was outside the current run. It exhausted 532,282,218 positive inner level pairs with score at most the reported minimum. Direct division in both balance equations and the common parity test found no better feasible pair. The independent part is the test of optimality. The proposed witnesses still come from the optimizer. This longer check is separate from the ordinary suite.

<details>
<summary>Repeat the full search check on Linux</summary>

~~~sh
PYTHONPATH=scripts python3 - <<'PY'
from multiprocessing import get_context
from check_gluing import check_record, minima, primitive
from companion_search import solve
from gap_records import delta, labels

def certify(f):
    rows = pairs = 0
    for a in range(1, f-1):
        for b in range(1, f-a):
            d = f-a-b
            if not primitive(a, b, d) or len(set(labels(a, b, d))) != 6:
                continue
            opt = solve(a, b, d)["minimum_gap"]
            row = dict(inputs=(a,b,d), levels=opt["levels"], gap=opt["end_gap"],
                       delta=delta(a,b,d), witness=opt["witness"])
            check_record(row)
            U, V, _, _ = minima(a, b, d)
            k, l = row["levels"][:2]
            score = d*k*U + a*l*V
            pairs += sum((score-d*i*U)//(a*V)
                         for i in range(1, (score-a*V)//(d*U)+1))
            rows += 1
    return rows, pairs

if not __debug__:
    raise SystemExit("Run without -O")
with get_context("fork").Pool(4) as pool:
    results = pool.imap_unordered(certify, range(256, 2, -1))
    totals = tuple(map(sum, zip(*results)))
    print(totals)
    assert totals == (488518, 532282218)
PY
~~~

</details>

## Review boundary

This run covers the project at the pinned versions. The [cross-version RH comparison](rh-bridge.md#verification-across-versions) runs separately and was outside this check. A release still needs review of the mathematical claims and a decision on merging and tagging. The [roadmap](../ROADMAP.md) tracks those steps and the open research questions.
