# Verification record for the integer prime blocks

The [source commit](https://github.com/LadyElinor/Curvy/commit/221a13304974eeac84ff0436db855fb49ce2e9a0) for [draft PR #1](https://github.com/LadyElinor/Curvy/pull/1) has Git tree `27158bc357e74d2b40b01f89160f25221e17326a`. The follow-up changes only Markdown. The [previous record](https://github.com/LadyElinor/Curvy/blob/38c58406886f617a3c64f2e5e60ca58f66f2681f/docs/verification.md) covers the prime-window criterion.

## Scope and inputs

The build used Lean 4.36.0 at `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, [Mathlib `fc4f59e`](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) and Python 3.12.16 on Linux. The [manifest](../lake-manifest.json) and [toolchain](../lean-toolchain) are unchanged.

The clean export started with tree `a92ae11a36c12809a5abb238cbf374e43dc14dad` and no Curvy build products. All nine dependency checkouts matched their pins and had clean tracked files. The only addition to this export was [the layer control](../scripts/check_layers.py), included before running the suite and replays. All 274 file hashes matched the final source index.

| Check | Result |
| --- | --- |
| [Local suite](../scripts/verify.py) | All 13 Python controls passed and each refused `-O`. The clean Lake build and the suite’s build both completed. |
| [Axiom and reachability audit](../scripts/audit_all.lean) | 4,089 declarations in 197 Curvy modules including the root. All modules are reachable. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. |
| Topic reports | All 22 passed, including the [layer report](../scripts/audit_layers.lean). The global audit checks all declarations. |
| Component kernel replays | 196 separate processes succeeded. The sorted names matched the complete module list, including the nine additions. |
| Root kernel replay | `replayFromImports` succeeded for `Curvy` with its imports loaded. |

The [new results](layer-blocks.md) include the equivalence of the quantified integer test and `Upper`, the implication from that test to RH and the leading term from prime squares. The unconditional estimate for the prime deficit is $o(n^3)$. The one-sided $n^{2+\varepsilon}$ bound on arbitrarily late blocks remains open.

### Finite checks

The new control checked 3,480 adjacent splits, 64 cubic samples and 12 products constructed directly using greatest common divisors and trial division. The [optional block runs](layer-blocks.md#reproduce-the-finite-checks) used outward-rounded logarithms. All 49 comparisons on 16–64 passed at $\varepsilon=1/3$. With $\varepsilon=1/4$, nine failed on 16–64 and all 181 passed on 36–216. There were no indeterminate comparisons. The earlier block correctly returned exit code 1 at $1/4$. The Lean proofs do not rely on these Python results.

The new control also refused `-OO` and parsed with the Python 3.8 grammar. Python 3.8 itself was not run. Separate in-memory mutations tested the cap boundary, factorial split, inclusion of the last layer, square cutoff, higher powers, upper logarithm endpoint and both decisions at the comparison threshold. Each mutation triggered a failure outside the normal run.

The [prime-window control](../scripts/check_prime_window.py) checked 112 coarse shifts, 3,483 factorial splits, 853 grid cells and 245 primitive-sum inputs. The [gluing control](../scripts/check_gluing.py) checked 488,518 six-label diagrams through total 256. The [four-face control](../scripts/check_four_faces.py) checked 375 pairs of product transitions, 38 determinant expansions and 20,404 endpoint pairs across 204 diagrams.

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
+ python3 scripts/check_layers.py
PASS layers: 3480 adjacent splits, 64 cube samples, 12 direct LCM products, 9 expected quarter-power violations
+ python3 scripts/check_moebius.py
+ python3 scripts/check_prime_window.py
PASS prime windows: 112 shifts, 3483 factorial splits, 853 cells, 245 triples
+ python3 scripts/check_resolution.py
+ python3 scripts/check_return_classes.py
+ python3 scripts/check_specialization.py
+ lake build
Build completed successfully (8280 jobs).
+ lake env lean scripts/audit_all.lean
Checked axiom dependencies of 4089 declarations in 197 Curvy modules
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
+ lake env lean scripts/audit_layers.lean
'Curvy.PrimeWindow.rh_of_primes' depends on axioms: [propext, Classical.choice, Quot.sound]
+ lake env lean scripts/audit_packet_trace.lean
+ lake env lean scripts/audit_prime_window.lean
+ lake env lean scripts/audit_resolution.lean
+ lake env lean scripts/audit_return_classes.lean
+ lake env lean scripts/audit_return_rigidity.lean
+ lake env lean scripts/audit_rh.lean
+ lake env lean scripts/audit_shared.lean
+ lake env lean scripts/audit_specialization.lean
+ lake env lean scripts/audit_spectral_tests.lean
Replayed 196 components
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
