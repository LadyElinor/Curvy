# Independent radical towers: verification receipt

Verified December 10, 2026 (America/Indiana/Indianapolis). This extension
starts from PR #1 head `c012cfb3bd9c8e4bbd8822a2a40f6e28ed09d439`, preserving
the earlier work beyond the question's cited `0aa2e527` revision.

## Pinned environment

- Lean: `leanprover/lean4:v4.36.0`.
- Mathlib: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (`v4.36.0`).
- `lean-toolchain` and `lake-manifest.json` were unchanged.
- The four new modules are imported by the root `Curvy.lean` target.

## Executed checks

| Check | Result |
| --- | --- |
| `lake build` | Exit 0; complete root project built successfully. |
| `lake env leanchecker Curvy.IndependentKummerAlgebra` | Exit 0; separate kernel replay. |
| `lake env leanchecker Curvy.IndependentPhaseCounts` | Exit 0; separate kernel replay. |
| `lake env leanchecker Curvy.IndependentTowerTrace` | Exit 0; separate kernel replay. |
| `lake env leanchecker Curvy.IndependentTowerDescent` | Exit 0; separate kernel replay. |
| Root-declaration replay with imports loaded, command below | Exit 0. |
| `lake env lean scripts/audit_independent_towers.lean` | Exit 0; all 38 theorem declarations audited. |
| `python3 scripts/check_independent_towers.py` | Exit 0; 48 phase/trace cases, 24 unit/shear orbit controls, 12 marginal controls. |
| `git diff --check` | Exit 0. |

The root replay command is the same individual-root strategy used by the
preceding tranche; it does not claim a successful grouped replay of every
imported module in one process.

```sh
lake env lean --stdin <<'LEAN'
import LeanChecker
#eval do Lean.initSearchPath (← Lean.findSysroot); replayFromImports `Curvy
LEAN
```

Every theorem's reported axioms are a subset of `propext`,
`Classical.choice`, and `Quot.sound`. No result depends on `sorryAx` or
a new axiom. The checked source contains no `sorry`, `admit`, or `axiom`
declarations. The reproducible audit source enumerates all theorem
declarations in the four new modules, including helper theorems.

| Module | Theorem declarations | SHA-256 of checked source |
| --- | ---: | --- |
| `IndependentKummerAlgebra.lean` | 9 | `4bc5cf7562469074ac3f404b300a42e315a874b4e552cb0ca41f01bd75f37b3e` |
| `IndependentPhaseCounts.lean` | 9 | `239f745d398ea0ea39d0f052314bf602bf7de8c667b769ee3501752a7d5f4b12` |
| `IndependentTowerTrace.lean` | 15 | `793648418087407827c826b83498e37e6e3052b836402ce2d11cf9623a1aa4ca` |
| `IndependentTowerDescent.lean` | 5 | `8d63ba4ecd6c151bc4f155207969a0021d28597f5ce7ab721a2e78632f9a892c` |

## Semantic scope

The formal results cover a valuation-homomorphism criterion, triangular
right-action algebra, product residue spaces, coefficient matrices
constructed from the existing one-digit maps, their finite traces and
normalization, and general equivariant finite quotients. In the descent
theorem the normalization is inherited from the source digit cover; it is
not recomputed from the size of the quotient. This distinction is necessary
for the coordinate-forgetting obstruction.

The actual arithmetic fields and valuations, cyclotomic unramifiedness,
Kummer duality, the inverse-limit Galois group, the differential-form
interpretation, infinite-product measure singularity, and comparisons with
alternative complexes are written mathematical arguments. Their status is
explicit in [the proof note](independent-radical-towers.md). They are not
silently imported as axioms into Lean. No full arithmetic trace identity,
spectral multiplicity statement, or RH conclusion is established here.
