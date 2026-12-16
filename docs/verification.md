# Verification record for integer readings and the gap theorem

The [source commit](https://github.com/LadyElinor/Curvy/commit/9d96d92a2802df297539fac16097941ad2759fd8) for [draft PR #1](https://github.com/LadyElinor/Curvy/pull/1) has Git tree `e6d480ad1d768cd5b5384377ad8e6ab3e85801f7`. The follow-up changes only Markdown. The [previous record](https://github.com/LadyElinor/Curvy/blob/dba7f45d4fca4012b41cb20b2c985348182ea7fc/docs/verification.md) covers the period lifts and shared readings.

## Scope and inputs

The build used Lean 4.36.0 at `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, [Mathlib `fc4f59e`](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) and Python 3.12.16 on Linux. The [manifest](../lake-manifest.json) and [toolchain](../lean-toolchain) are unchanged.

A fresh Git export started without Curvy build products. Its build and the working build shared the nine pinned dependency checkouts, with no tracked changes in any of them. The two Curvy build directories were separate. The clean run began with the original integer control. During testing we strengthened that single Python file, reran it in the clean export and ran the complete suite with the revised control in the working tree. All 343 source files in the resulting export matched the source commit by Git blob hash. The Lean code and reports were identical throughout both runs.

| Check | Result |
| --- | --- |
| [Verification script](../scripts/verify.py) | All 17 controls passed. Each refused optimization with `-O`. Both builds completed with 8,664 jobs. |
| [Axiom and reachability audit](../scripts/audit_all.lean) | 5,217 declarations across 253 Curvy modules including the root. Every component was reachable. All dependencies were confined to `propext`, `Classical.choice` and `Quot.sound`. |
| Topic reports | All 26 passed. The [integer report](../scripts/audit_jet.lean) prints 15 types and the dependencies of all 73 public theorems across the nine new modules. We compared the names with the source declarations. |
| Component kernel replays | All 252 component processes passed in the working build. Sorting their names and comparing with the source list gave an exact match. |
| Root replay | `replayFromImports` passed for `Curvy`. |

The [proof guide](integer-jets.md) describes the common integer normalization, local choices and the gap obstruction. The audit checks the proofs under their stated hypotheses. The result concerns one balanced slot at each prime. The shared-input height comparison remains open.

## Additional checks

- The [integer control](../scripts/check_jet.py) checked local congruences and the peak predicate on 16,640 integer pairs. It tested all 1,259 ordered primitive sums with $c\le64$. Of those, 162 required a shift from the first representative and the largest first positive shift was 4.
- At $c\le12$ it tested 5,822 determinants and 247 refinement averages by counting common entries in the raw return matrices. On $1\le n\le36863$ it found 36,466 jumps larger than $1/1000$ modulo one by two exact calculations. The general lower bound is a Lean theorem.
- An early version of the control only tested the peak predicate on representatives already satisfying the residue condition. A deliberately relaxed threshold could pass. The new independent checks include off-class inputs and zero. All 13 in-memory mutations were rejected. They changed signs, coefficients, the exceptional correction, peak thresholds, the raw label size, the trace divisor, the average, the factorial constant or the jump test.
- The integer control also refused `-OO` and parsed with the Python 3.8 grammar. It ran under Python 3.12. The separate bounded power search and the historical six-label exhaustion below were outside this run.

## Command log

To reproduce the suite and replay serially in a fresh checkout, run `lake exe cache get` and `python3 scripts/verify.py --replay`. The verification run split the suite and replay into separate processes, with up to three replay workers.

```bash
set -euo pipefail
logdir=$(mktemp -d)
python3 scripts/verify.py > "$logdir/verify.log" 2>&1
find Curvy -name '*.lean' | sed -e 's/\.lean$//' -e 's|/|.|g' | LC_ALL=C sort > "$logdir/modules"
lake env bash -ec 'xargs -n 1 -P 3 leanchecker -v' \
  < "$logdir/modules" > "$logdir/replay.log" 2>&1
diff -u "$logdir/modules" <(sed -n 's/^replaying //p' "$logdir/replay.log" | LC_ALL=C sort)
python3 -c 'import sys; sys.path.insert(0,"scripts"); import verify; verify.run("lake","env","lean","--stdin",source=verify.ROOT_REPLAY)' \
  >> "$logdir/replay.log" 2>&1
```

<details>
<summary>Recorded commands and selected output</summary>

```text
+ python3 scripts/check_arithmetic_geometry.py
+ python3 scripts/check_cohomology.py
+ python3 scripts/check_companions.py
+ python3 scripts/check_four_faces.py
+ python3 scripts/check_gluing.py
+ python3 scripts/check_independent_towers.py
+ python3 scripts/check_jet.py
PASS jets: 16640 integer pairs, 1259 ordered triples, 162 needed a shift, largest first positive shift 4, 5822 determinant tests, 247 averages, 36466 large jumps on 1..36863
+ python3 scripts/check_joint_determinant.py
+ python3 scripts/check_layers.py
+ python3 scripts/check_lifts.py
+ python3 scripts/check_local_x.py
+ python3 scripts/check_moebius.py
+ python3 scripts/check_prime_orders.py
+ python3 scripts/check_prime_window.py
+ python3 scripts/check_resolution.py
+ python3 scripts/check_return_classes.py
+ python3 scripts/check_specialization.py
+ lake build
Build completed successfully (8664 jobs).
+ lake env lean scripts/audit_all.lean
Checked axiom dependencies of 5217 declarations in 253 Curvy modules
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
+ lake env lean scripts/audit_jet.lean
+ lake env lean scripts/audit_joint_determinant.lean
+ lake env lean scripts/audit_layers.lean
+ lake env lean scripts/audit_lifts.lean
+ lake env lean scripts/audit_local_x.lean
+ lake env lean scripts/audit_packet_trace.lean
+ lake env lean scripts/audit_prime_orders.lean
+ lake env lean scripts/audit_prime_window.lean
+ lake env lean scripts/audit_resolution.lean
+ lake env lean scripts/audit_return_classes.lean
+ lake env lean scripts/audit_return_rigidity.lean
+ lake env lean scripts/audit_rh.lean
+ lake env lean scripts/audit_shared.lean
+ lake env lean scripts/audit_specialization.lean
+ lake env lean scripts/audit_spectral_tests.lean
replaying Curvy.Jet.Balanced
replaying Curvy.Jet.Content
replaying Curvy.Jet.Gap
replaying Curvy.Jet.Mean
replaying Curvy.Jet.Integer
replaying Curvy.Jet.Oscillation
replaying Curvy.Jet.Spectrum
replaying Curvy.Jet.Sharp
replaying Curvy.Jet.Trace
+ lake env lean --stdin
```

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
