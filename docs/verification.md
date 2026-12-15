# Verification record for the marked return comparison

The source candidate for [draft PR #1](https://github.com/LadyElinor/Curvy/pull/1) is [b52d237](https://github.com/LadyElinor/Curvy/commit/b52d237044472cbb61f134d997cc87e03006dc6f). Its Git tree is `8f0ed1ba9148993ee20013259b0b4b88e7bd7727`. This record applies to the source and controls in that tree. The accompanying documentation update changes only Markdown.

## Scope and inputs

The build used Lean 4.36.0 at `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, [Mathlib `fc4f59e`](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842), and Python 3.12.16 on Linux. The [manifest](../lake-manifest.json) and [toolchain](../lean-toolchain) are unchanged.

The source checkout was exported from the staged index into a new directory with no Curvy build artifacts. Only the dependency directory was reused. All nine dependency revisions matched the manifest and their tracked files were clean. The Git blob hashes of all 204 checked-out files matched the candidate tree.

| Check | Result |
| --- | --- |
| [Local suite](../scripts/verify.py) | All ten Python controls passed. All ten refused optimized Python. The fresh Lake build succeeded. |
| [Axiom and reachability audit](../scripts/audit_all.lean) | 3,085 declarations in 145 Curvy modules including the root. Every component is reachable. All dependencies lie within `propext`, `Classical.choice` and `Quot.sound`. |
| Topic reports | All 16 ran successfully, including [joint determinants](../scripts/audit_joint_determinant.lean) and [resolution](../scripts/audit_resolution.lean). These reports inspect selected declarations. The project-wide audit checks all declarations. |
| Component kernel replays | 144 separate processes completed. The sorted list of replayed names exactly matched the component files. |
| Root kernel replay | `replayFromImports` succeeded for `Curvy` with its imports loaded. |

The [determinant control](../scripts/check_joint_determinant.py) expanded 199 full polynomials on six rings. The [resolution control](../scripts/check_resolution.py) tested 597 refinements and 220 quotient rings, including the early cutoff and stable scores at $1+8=9$.

## Command log

For a fresh checkout, `lake exe cache get` followed by `python3 scripts/verify.py --replay` runs the same checks serially. This run used the ordinary suite, then four independent replay processes at a time. The following commands reproduce that split from the candidate root. The list comparison is sensitive to both missing and duplicate names.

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

The Python interpreter path is shortened here. Each command completed successfully.

~~~text
+ python3 scripts/check_arithmetic_geometry.py
+ python3 scripts/check_cohomology.py
+ python3 scripts/check_companions.py
+ python3 scripts/check_gluing.py
+ python3 scripts/check_independent_towers.py
+ python3 scripts/check_joint_determinant.py
PASS joint determinant: 199 ordered pairs on six rings, including eight-row table
+ python3 scripts/check_moebius.py
+ python3 scripts/check_resolution.py
PASS resolution: 597 lift tests, 220 quotient rings, 1 + 8 = 9
+ python3 scripts/check_return_classes.py
+ python3 scripts/check_specialization.py
+ lake build
Build completed successfully (7922 jobs).
+ lake env lean scripts/audit_all.lean
Checked axiom dependencies of 3085 declarations in 145 Curvy modules
+ lake env lean scripts/audit_arithmetic_geometry.lean
+ lake env lean scripts/audit_cohomology.lean
+ lake env lean scripts/audit_companions.lean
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
+ lake env lean scripts/audit_specialization.lean
+ lake env lean scripts/audit_spectral_tests.lean
+ lake env bash -ec 'xargs -n 1 -P 4 leanchecker -v < ../modules'
+ diff -u ../modules <(sed -n 's/^replaying //p' ../replay.log | LC_ALL=C sort)
+ lake env lean --stdin
+ wc -l ../modules
144 ../modules
~~~

</details>

## Review boundary

This run covers the project at the pinned versions. The [cross-version RH comparison](rh-bridge.md#verification-across-versions) runs separately and was outside this check. A release still needs review of the mathematical claims and a decision on merging and tagging. The [roadmap](../ROADMAP.md) tracks those steps and the open research questions.
