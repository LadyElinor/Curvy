# Verification record for the four-face comparison

The [source candidate](https://github.com/LadyElinor/Curvy/commit/65d5cbe0c66652382bdf7007506fb44d2a14031f) for [draft PR #1](https://github.com/LadyElinor/Curvy/pull/1) has Git tree `68af1cb7175a4ab2ff3468ffbb12db523ee5b5f7`. The follow-up commit changes only Markdown. The [previous record](https://github.com/LadyElinor/Curvy/blob/841c724f3f0d7e5305b396fd53f3afc5e6a6ac68/docs/verification.md) covers spectral counting and shared labels.

## Scope and inputs

The build used Lean 4.36.0 at `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, [Mathlib `fc4f59e`](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) and Python 3.12.16 on Linux. The [manifest](../lake-manifest.json) and [toolchain](../lean-toolchain) are unchanged.

The clean build started from the staged tree `be95f17c976a5241d9786b1500834bc7f0a49a56` with no Curvy build artifacts. All 243 exported file hashes matched the index. The nine dependency checkouts matched the pins and had clean tracked files. Lake built all 171 components and the root. The ordinary suite and kernel replays ran against that build.

The final candidate changed only [the four-face Python control](../scripts/check_four_faces.py) to retain Python 3.8 syntax and arithmetic support, check the sample counts and report a failed existence test explicitly. All 243 hashes matched the final index. The full ordinary suite ran again. The Lean sources were unchanged. All 688 compiled files across the `.olean`, `.olean.private`, `.olean.server` and `.ir` sets matched the replayed build byte for byte.

| Check | Result |
| --- | --- |
| [Local suite](../scripts/verify.py) | All 11 Python controls passed. Each refused optimized Python. Both building from scratch and checking the final candidate with the same Lean artifacts succeeded. |
| [Axiom and reachability audit](../scripts/audit_all.lean) | 3,718 declarations in 172 Curvy modules including the root. Every component is reachable. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. |
| Topic reports | All 20 passed, including [the four-face report](../scripts/audit_four_faces.lean). These report selected declarations. The project-wide audit checks all declarations. |
| Component kernel replays | 171 separate processes completed. The sorted list of replayed names exactly matched the component files. |
| Root kernel replay | `replayFromImports` succeeded for `Curvy` with its imports loaded. |

The [new checks](four-faces.md#reproduce) covered 375 pairs of simultaneous return maps, 38 full determinant expansions, 204 diagrams and 20,404 endpoint pairs. They compared the endpoint conditions and predicted lift counts against direct congruence enumeration, then checked the optimizer witnesses and finite positive lifts. The same script passed under Python 3.13.5 and refused both `-O` and `-OO` there. Python 3.8 syntax was checked separately. The 3.8 runtime was not exercised.

In six additional in-memory trials, each individual change triggered a failed assertion. The changes used a single factor of `p` for the kernel, dropped either gcd test, capped positive lifts at the first period, skipped primitivity or forced one lift per successful period. These trials ran separately from the ordinary suite.

The [gluing control](../scripts/check_gluing.py) checked 488,518 ordered diagrams with six distinct labels through total 256 and verified the ten retained records. The [determinant control](../scripts/check_joint_determinant.py) expanded 199 polynomials on individual rings. The [resolution control](../scripts/check_resolution.py) tested 597 refinements and 220 quotient rings.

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
Build completed successfully (7980 jobs).
+ lake env lean scripts/audit_all.lean
Checked axiom dependencies of 3718 declarations in 172 Curvy modules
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
+ lake env lean scripts/audit_resolution.lean
+ lake env lean scripts/audit_return_classes.lean
+ lake env lean scripts/audit_return_rigidity.lean
+ lake env lean scripts/audit_rh.lean
+ lake env lean scripts/audit_shared.lean
+ lake env lean scripts/audit_specialization.lean
+ lake env lean scripts/audit_spectral_tests.lean
+ lake env bash -ec 'xargs -n 1 -P 4 leanchecker -v < ../modules6'
+ diff -u ../modules6 <(sed -n 's/^replaying //p' ../replay6.log | LC_ALL=C sort)
+ lake env lean --stdin
+ wc -l ../modules6
171 ../modules6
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
