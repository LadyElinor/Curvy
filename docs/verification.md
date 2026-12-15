# Verification record for exact prime orders

The [source commit](https://github.com/LadyElinor/Curvy/commit/827658d9c6aef7ea250361c96717dd45fe56cb45) for [draft PR #1](https://github.com/LadyElinor/Curvy/pull/1) has Git tree `18a6090527d1b20e0f868dfadcd9332b5ca8c549`. The follow-up changes only Markdown. The [previous record](https://github.com/LadyElinor/Curvy/blob/7da62b3e8be2e0cc56c37d6f0a00c17ac52ec1d6/docs/verification.md) covers the integer prime blocks.

## Scope and inputs

The build used Lean 4.36.0 at `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, [Mathlib `fc4f59e`](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) and Python 3.12.16 on Linux. The [manifest](../lake-manifest.json) and [toolchain](../lean-toolchain) are unchanged. The optional power search used GCC 14.2.0 in C++17 mode.

The clean export started with tree `0563967ff0520f42bc4930dc4bec81b4b808238b` and no Curvy build products. All nine dependency checkouts matched their pins and had clean tracked files. All Lean files were present before the clean build and were unchanged thereafter. The only additions to that export were the [Python control](../scripts/check_prime_orders.py) and the [bounded search](../scripts/prime_order_search.cpp). The suite and optional search ran again after the finite-field check was strengthened. All 291 file hashes matched the final source index.

| Check | Result |
| --- | --- |
| [Local suite](../scripts/verify.py) | All 14 Python controls passed and each refused `-O`. Both builds completed with 8,308 jobs. |
| [Axiom and reachability audit](../scripts/audit_all.lean) | 4,348 declarations in 210 Curvy modules including the root. Every module is reachable. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. |
| Topic reports | All 23 passed. The [prime-order report](../scripts/audit_prime_orders.lean) prints six theorem types and 59 axiom lists. |
| Component kernel replays | 209 separate processes succeeded. The sorted names matched the complete module list, including all 13 new modules. |
| Root kernel replay | `replayFromImports` succeeded for `Curvy` with its imports loaded. |

The [proof guide](prime-orders.md) separates the unconditional arithmetic, the hypotheses used to obtain the height bounds and the further power exclusions. In particular, the standard axiom list for `beal_of_comparison` coexists with its three explicit hypotheses `Comparison`, `Bounded` and `TwoCubes`. The run did not import or rebuild the external Beal formalization.

## New finite checks

- The default control tested the order-three selection on 1 through 4,096, compared 282 shared output sets and checked 5,670 paired minima with rational arithmetic. It compared 542 fibres over the prime fields of sizes 13, 37, 61, 73 and 97.
- Enumerating $x^3y^4z^5$ gave 3,721 distinct 3-full values through $10^9$. With $a\le b$ and $a+b=c$, the only primitive 3-full triple in this range was $(271^3,9\cdot438^3,919^3)$. The control also tested nine sieve witnesses and an elliptic-curve example with $v_{29}(c)=6$.
- The optional search generated the distinct powers below $2^{57}$ for exponents at least four (23,299 values) and at least three (546,773 values). Both sets include 1. The search tested 271,433,350 unordered pairs with repetition in the first set against the second. It found 167 sum hits, 258 difference hits and zero coprime hits. These counts agree with the [Section 2 benchmark](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/verification/README.md). This executable check does not discharge `Bounded` in Lean.

The new Python control also refused `-OO` and parsed with Python’s 3.8 grammar. Python 3.8 itself was not run. An initial mutation of the fourth-root twist affected both finite-field calculations and escaped detection. Expanding the direct polynomial independently fixed the check. On the final version all nine in-memory mutations caused assertion failures. They changed the order, prime cutoff, shared row, twist, sign in the lift, common reading count, rate increment, 3-full generator and elliptic multiple. These mutations ran separately from the suite.

## Command log

For a fresh checkout, `lake exe cache get` followed by `python3 scripts/verify.py --replay` runs the main suite and kernel replays serially. The optional bounded search runs separately and requires a C++17 compiler. The clean pass ran the suite and up to four replay processes in parallel after the Lake build. The selected output combines the final suite with the clean kernel replays. The commands below reproduce the checks in sequence from the candidate root. The list comparison is sensitive to both missing and duplicate names.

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
python3 scripts/check_prime_orders.py --bounded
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
+ python3 scripts/check_prime_orders.py
PASS prime orders: 282 shared rows, 542 fibres, 5670 pivot tests, 1 primitive 3-full triple through 10^9
+ python3 scripts/check_prime_window.py
+ python3 scripts/check_resolution.py
+ python3 scripts/check_return_classes.py
+ python3 scripts/check_specialization.py
+ lake build
Build completed successfully (8308 jobs).
+ lake env lean scripts/audit_all.lean
Checked axiom dependencies of 4348 declarations in 210 Curvy modules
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
+ lake env lean scripts/audit_packet_trace.lean
+ lake env lean scripts/audit_prime_orders.lean
'Curvy.PrimeOrders.refined' depends on axioms: [propext, Classical.choice, Quot.sound]
'Curvy.PrimeOrders.obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
'Curvy.PrimeOrders.beal_of_comparison' depends on axioms: [propext, Classical.choice, Quot.sound]
+ lake env lean scripts/audit_prime_window.lean
+ lake env lean scripts/audit_resolution.lean
+ lake env lean scripts/audit_return_classes.lean
+ lake env lean scripts/audit_return_rigidity.lean
+ lake env lean scripts/audit_rh.lean
+ lake env lean scripts/audit_shared.lean
+ lake env lean scripts/audit_specialization.lean
+ lake env lean scripts/audit_spectral_tests.lean
Replayed 209 components
+ lake env lean --stdin
+ python3 scripts/check_prime_orders.py --bounded
PASS bounded powers: 23299 546773 271433350 167 258 0
PASS prime orders: 282 shared rows, 542 fibres, 5670 pivot tests, 1 primitive 3-full triple through 10^9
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
