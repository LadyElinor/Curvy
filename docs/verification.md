# Verification record for local tests on X

The [source commit](https://github.com/LadyElinor/Curvy/commit/8e24c7a4008c8fc0f4e9f2dacb43f2e968e737a1) for [draft PR #1](https://github.com/LadyElinor/Curvy/pull/1) has Git tree `8ec5e12f286247dc02d1140798e497190648da4e`. The follow-up changes only Markdown. The [previous record](https://github.com/LadyElinor/Curvy/blob/90ef384469c430e6dad163206143d133cdbf3afd/docs/verification.md) covers the exact orders, height reductions and bounded search.

## Scope and inputs

The build used Lean 4.36.0 at `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, [Mathlib `fc4f59e`](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) and Python 3.12.16 on Linux. The [manifest](../lake-manifest.json) and [toolchain](../lean-toolchain) are unchanged. The optional power search used GCC 14.2.0 in C++17 mode.

The clean build started with tree `aaa40393da470a0eb709f1db6c96ab85d53df06b` and no Curvy build products. All nine dependency checkouts matched their pins and had clean tracked files. The [new control](../scripts/check_local_x.py) and [its registration](../scripts/verify.py) were the only changes to this export during the build. All 310 files in the final source index matched the export by Git blob hash. Every Lean source was present before the clean build and unchanged thereafter.

| Check | Result |
| --- | --- |
| [Local suite](../scripts/verify.py) | All 15 Python controls passed and each refused `-O`. Both builds completed with 8,392 jobs. |
| [Axiom and reachability audit](../scripts/audit_all.lean) | 4,641 declarations in 226 Curvy modules including the root. Every module is reachable. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. |
| Topic reports | All 24 passed. The [local X report](../scripts/audit_local_x.lean) prints eight theorem types and 60 axiom lists. |
| Component kernel replays | 225 separate processes succeeded. The sorted names matched the complete module list, including the 16 additions. |
| Root kernel replay | `replayFromImports` succeeded for `Curvy` with its imports loaded. |

The [proof guide](local-x.md) distinguishes the optimized test from a realization of the first-order coefficients. The latter needs two error laws, normalization at the prime and bounds on the coordinates of the columns. The strengthened height consequence also requires `LocalX.Upper` and `OtherReadings`. These are theorem arguments and do not appear in an axiom list.

## New finite checks

- Lifting the cleared equation gave 1,080 marks over eight primes from 5 to 97, for orders three through seven, both choices of the square root of minus one and three unit multipliers. For each visible sixth root of unity the control checked the displacement and the inverse fourth-root branch modulo $p^{m+2}$. It checks only roots already visible in the prime field. Lean works over the algebraic closure.
- The rational-column check used four primes, 19 orders from 3 to 21 and all integer half-weights from 0 to twice the order. It solved the kernel equation and compared the pivot sum to the predicted minimum in all 1,900 cases.
- Adaptive Simpson quadrature independently evaluated 16 fibre means with two derivative bounds and both flag heights. The checks use nearby weights on both sides of each optimum and a tolerance of $10^{-10}$ on the mean. The script also compared the retained margins at every order from 4 through 1,000.
- The optional [bounded search](../scripts/prime_order_search.cpp) again tested both signs on 271,433,350 pairs below $2^{57}$. It found 167 sum hits, 258 difference hits and zero coprime hits. This computational check does not discharge the Lean hypothesis `Bounded`.

An additional Lean check instantiated the [example at 5](local-x.md#when-the-prime-divides-its-order) for $1+624=625$ and $1+3124=3125$. It used only the three allowed axioms and ran separately from the project count.

Separately, the new Python control refused `-OO` and parsed with Python’s 3.8 grammar. Python 3.8 itself was not run. Ten in-memory mutations each triggered an assertion failure. They changed the inverse sign, cleared polynomial, contact depth, kernel sign, first-order coefficient, divisibility exception, weight, profile mass, fibre share or retained fifth-order margin.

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
+ python3 scripts/check_local_x.py
PASS local X: 1080 lifted marks, 1900 kernel cases, 16 integrated means
+ python3 scripts/check_moebius.py
+ python3 scripts/check_prime_orders.py
PASS prime orders: 282 shared rows, 542 fibres, 5670 pivot tests, 1 primitive 3-full triple through 10^9
+ python3 scripts/check_prime_window.py
+ python3 scripts/check_resolution.py
+ python3 scripts/check_return_classes.py
+ python3 scripts/check_specialization.py
+ lake build
Build completed successfully (8392 jobs).
+ lake env lean scripts/audit_all.lean
Checked axiom dependencies of 4641 declarations in 226 Curvy modules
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
+ lake env lean scripts/audit_local_x.lean
'Curvy.PrimeOrders.Isolated.five_exception' depends on axioms: [propext, Classical.choice, Quot.sound]
'Curvy.PrimeOrders.LocalX.step_four_five' depends on axioms: [propext, Classical.choice, Quot.sound]
'Curvy.PrimeOrders.LocalX.height' depends on axioms: [propext, Classical.choice, Quot.sound]
'Curvy.PrimeOrders.LocalX.Coefficients.measured_readings' depends on axioms: [propext, Classical.choice, Quot.sound]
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
Replayed 225 components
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
