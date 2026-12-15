# Verification record for period lifts and shared readings

The [source commit](https://github.com/LadyElinor/Curvy/commit/ae78fd0d72e5ca8c96696db50f488f7fc1e7e2d4) for [draft PR #1](https://github.com/LadyElinor/Curvy/pull/1) has Git tree `46e8e7b1cd6e1fbabb3de645e977688466e9c207`. The follow-up changes only Markdown. The [previous record](https://github.com/LadyElinor/Curvy/blob/96ae224354d40a7eb307336466779392bbd7bf23/docs/verification.md) covers the first isolated tests on X.

## Scope and inputs

The build used Lean 4.36.0 at `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, [Mathlib `fc4f59e`](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) and Python 3.12.16 on Linux. The [manifest](../lake-manifest.json) and [toolchain](../lean-toolchain) are unchanged. The optional power search used GCC 14.2.0 in C++17 mode.

A fresh export of the source tree started without Curvy build products. Its clean build and axiom audit used the same nine pinned, tracked-clean dependency checkouts as the suite. For the suite and kernel replays, an independent working export built the existing project and the first ten new modules, then added the remaining eight modules and the root import. The tests and their registration were added before the suite. All 331 tracked source files matched the Git index byte for byte. The two exports used distinct project build directories.

| Check | Result |
| --- | --- |
| [Verification script](../scripts/verify.py) | All 16 controls passed and each refused optimized Python. The build completed with 8,646 jobs. |
| [Axioms and reachability](../scripts/audit_all.lean) | All 4,991 declarations across 244 modules including the root. No unreachable source modules or axioms outside `propext`, `Classical.choice` and `Quot.sound`. |
| Topic reports | All 25 passed. The [new report](../scripts/audit_lifts.lean) prints 12 theorem or definition types and 41 axiom lists. |
| Component kernel replays | 243 individual processes passed. The sorted replay names matched the full list of component modules, including the 18 additions. |
| Root replay | `replayFromImports` passed for `Curvy`. |

The [proof guide](period-lifts.md) separates the exact isolated profile from the two common-kernel bounds. The latter take chart data as arguments. The axiom audit cannot discharge a theorem hypothesis. The global height estimate and power exclusions still require independent proofs.

## Additional checks

- The [new control](../scripts/check_lifts.py) works with polynomials in a bracket whose evaluation squares to $p$. It checks primes 2, 3, 5 and 7, exponents 0 through 12 and each allowed integer power of that bracket as a scale. It checked 196 isolated maxima and 1,960 upper readings. Of those, 1,927 had finite valuation and 33 were zero outputs. It also checked 52 cases with both upper readings. The script uses exact rational arithmetic for all finite valuations. This matters at the boundary $-1/2+1/3=-1/6$, where floating-point rounding caused a false failure during development.
- The control also refused `-OO` and parsed with the Python 3.8 grammar. Python 3.8 itself was outside this check. Ten in-memory mutations each triggered assertion failures. The mutations changed the inverse scale, slot action on the flag, kernel sign, derivative denominator, Frobenius exponent, half-integral valuation (two variants), contact gap, cancellation sign or upper root.
- The [dyadic example](period-lifts.md#a-dyadic-example) was elaborated separately. Lean checked the existence of a root of $s^2=8$ with the required first coefficient and the resulting bound using the three allowed axioms. This example is outside the module and declaration counts.
- The optional [bounded search](../scripts/prime_order_search.cpp) tested both signs on 271,433,350 pairs below $2^{57}$. The 167 sum hits and 258 difference hits included zero coprime hits. This computational check leaves `Bounded` as an explicit Lean premise.

## Command log

For a fresh checkout, `lake exe cache get` followed by `python3 scripts/verify.py --replay` runs the main suite and kernel replays serially. The optional bounded search runs separately and requires a C++17 compiler. The verification run used up to four replay processes in parallel with the suite. The selected output below normalizes the path of the Python executable. The commands below reproduce the checks in sequence from the candidate root. The list comparison is sensitive to both missing and duplicate names.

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
+ python3 scripts/check_gluing.py
+ python3 scripts/check_independent_towers.py
+ python3 scripts/check_joint_determinant.py
+ python3 scripts/check_layers.py
+ python3 scripts/check_lifts.py
PASS lifts: 196 isolated maxima, 1927/1960 finite upper readings, 52 double tests
+ python3 scripts/check_local_x.py
PASS local X: 1080 lifted marks, 1900 kernel cases, 16 integrated means
+ python3 scripts/check_moebius.py
+ python3 scripts/check_prime_orders.py
+ python3 scripts/check_prime_window.py
+ python3 scripts/check_resolution.py
+ python3 scripts/check_return_classes.py
+ python3 scripts/check_specialization.py
+ lake build
Build completed successfully (8646 jobs).
+ lake env lean scripts/audit_all.lean
Checked axiom dependencies of 4991 declarations in 244 Curvy modules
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
+ lake env lean scripts/audit_lifts.lean
'Curvy.PrimeOrders.LocalX.Periods.two_lifts' depends on axioms: [propext, Classical.choice, Quot.sound]
'Curvy.PrimeOrders.LocalX.Periods.column_image' depends on axioms: [propext, Classical.choice, Quot.sound]
'Curvy.PrimeOrders.LocalX.Periods.real_peak' depends on axioms: [propext, Classical.choice, Quot.sound]
'Curvy.PrimeOrders.LocalX.Periods.measured_slots' depends on axioms: [propext, Classical.choice, Quot.sound]
'Curvy.PrimeOrders.LocalX.Periods.shared_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
'Curvy.PrimeOrders.LocalX.Periods.shared_double' depends on axioms: [propext, Classical.choice, Quot.sound]
'Curvy.PrimeOrders.LocalX.Periods.dyadic_double' depends on axioms: [propext, Classical.choice, Quot.sound]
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
Replayed 243 components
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
