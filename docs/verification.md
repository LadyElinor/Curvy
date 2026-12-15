# Verification record for spectral counting and shared labels

The source candidate for [draft PR #1](https://github.com/LadyElinor/Curvy/pull/1) is [da5b806](https://github.com/LadyElinor/Curvy/commit/da5b8065003512f8e18254d315579b86cee78a19). Its Git tree is `3a0152a83ce1183147380c97092cf0e2e6671405`. This record applies to the source and controls in that tree. The accompanying documentation update changes only Markdown. The [earlier verification record](https://github.com/LadyElinor/Curvy/blob/c14d764a611ceee84a9f71e021fb43acfbe2f346/docs/verification.md) covers the six-label result.

## Scope and inputs

The build used Lean 4.36.0 at `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, [Mathlib `fc4f59e`](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842), and Python 3.12.16 on Linux. The [manifest](../lake-manifest.json) and [toolchain](../lean-toolchain) are unchanged.

Verification ran in two passes. Both checkouts were exported from the staged index. In each, the nine dependency revisions matched the manifest and their tracked files were clean.

1. The [spectral source](https://github.com/LadyElinor/Curvy/commit/98bf7099cf9f04ada82a5e73b416c9b22badb563) at tree `a12f9f245f098f8315017e8c1238aefc10b0e8eb` started without Curvy build artifacts. All 227 file hashes matched. The full suite and 18 topic reports passed. The audit checked 3,417 declarations in 161 modules. All 160 components and the root passed kernel replay.
2. The [shared-label source](https://github.com/LadyElinor/Curvy/commit/da5b8065003512f8e18254d315579b86cee78a19) added three modules, one root import and a topic report. All 231 file hashes matched. The second checkout reused the first pass's build for unchanged components and rebuilt all three additions and the root. The suite and all replays ran again. The table below reports the combined source.

| Check | Result |
| --- | --- |
| [Local suite](../scripts/verify.py) | All ten Python controls passed. All ten refused optimized Python. The Lake build succeeded. |
| [Axiom and reachability audit](../scripts/audit_all.lean) | 3,510 declarations in 164 Curvy modules including the root. Every component is reachable. All dependencies lie within `propext`, `Classical.choice` and `Quot.sound`. |
| Topic reports | All 19 ran successfully, including [counting and the real profile](../scripts/audit_counting.lean) and [shared labels](../scripts/audit_shared.lean). These reports inspect selected declarations. The project-wide audit checks all declarations. |
| Component kernel replays | 163 separate processes completed. The sorted list of replayed names exactly matched the component files. |
| Root kernel replay | `replayFromImports` succeeded for `Curvy` with its imports loaded. |

The [independent shared-label check](shared-label.md#independent-finite-check) enumerated 1,440 endpoint pairs by counting equal columns in corresponding raw matrix rows. Among 1,296 pairs in the first example, independent choices accepted all pairs and a common choice accepted 432. In the second case the counts were 9 and 3 among 144. This supplementary calculation ran separately from the suite.

The [determinant control](../scripts/check_joint_determinant.py) expanded 199 full polynomials on six rings. The [resolution control](../scripts/check_resolution.py) tested 597 refinements and 220 quotient rings, including the early cutoff and stable scores at $1+8=9$.

The [gluing control](../scripts/check_gluing.py) checked witnesses for 488,518 ordered diagrams with six distinct labels through total 256. It independently certified the ten retained records. Regenerating [the fixture](gap-records.json) produced a byte-for-byte match. The [proof note](six-label-gap.md) explains the five individual minima proved in Lean.

## Command log

For a fresh checkout, `lake exe cache get` followed by `python3 scripts/verify.py --replay` runs the same checks serially. The second pass ran the suite and four independent replay processes at a time in parallel after the Lake build. The commands below reproduce the checks in sequence from the candidate root. The list comparison is sensitive to both missing and duplicate names.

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

The Python interpreter path is shortened here. The combined source log groups commands by check. Each command completed successfully.

~~~text
+ python3 scripts/check_arithmetic_geometry.py
+ python3 scripts/check_cohomology.py
+ python3 scripts/check_companions.py
+ python3 scripts/check_gluing.py
PASS: 488518 six-label diagrams, 10 record certificates
+ python3 scripts/check_independent_towers.py
+ python3 scripts/check_joint_determinant.py
PASS joint determinant: 199 ordered pairs on six rings, including eight-row table
+ python3 scripts/check_moebius.py
+ python3 scripts/check_resolution.py
PASS resolution: 597 lift tests, 220 quotient rings, 1 + 8 = 9
+ python3 scripts/check_return_classes.py
+ python3 scripts/check_specialization.py
+ lake build
Build completed successfully (7964 jobs).
+ lake env lean scripts/audit_all.lean
Checked axiom dependencies of 3510 declarations in 164 Curvy modules
+ lake env lean scripts/audit_arithmetic_geometry.lean
+ lake env lean scripts/audit_cohomology.lean
+ lake env lean scripts/audit_companions.lean
+ lake env lean scripts/audit_counting.lean
+ lake env lean scripts/audit_distinct.lean
+ lake env lean scripts/audit_exterior.lean
+ lake env lean scripts/audit_geometry.lean
+ lake env lean scripts/audit_gluing.lean
+ lake env lean scripts/audit_growth.lean
+ lake env lean scripts/audit_independent_towers.lean
+ lake env lean scripts/audit_joint_determinant.lean
+ lake env lean scripts/audit_packet_trace.lean
+ lake env lean scripts/audit_resolution.lean
+ lake env lean scripts/audit_return_classes.lean
+ lake env lean scripts/audit_return_rigidity.lean
+ lake env lean scripts/audit_rh.lean
+ lake env lean scripts/audit_shared.lean
+ lake env lean scripts/audit_specialization.lean
+ lake env lean scripts/audit_spectral_tests.lean
+ lake env bash -ec 'xargs -n 1 -P 4 leanchecker -v < ../modules5'
+ diff -u ../modules5 <(sed -n 's/^replaying //p' ../replay5.log | LC_ALL=C sort)
+ lake env lean --stdin
+ wc -l ../modules5
163 ../modules5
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
