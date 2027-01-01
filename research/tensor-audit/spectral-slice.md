# Compiled recurrence and mode expansion

**31 December 2026** · [Upstream revision a2bbc6fd](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185) · follow-up to [the scalar audit](calibration.md).

The previous checkpoint isolated a single undetermined scalar by elementary algebra. This checkpoint goes beyond source inspection. We built an isolated slice of the **actual** arithmetic tensor curve formalization and checked a sufficient condition for positive-time agreement to determine that scalar. The condition includes the upstream spectral predicate. The existence and independent construction of that spectral input remain the principal questions.

## What was compiled

A single minimal Lake library with the pinned upstream Lean 4.34.1 compiler (commit `5045d0056413266e57c625dcd7c365b10e377c52`) contains the transitive OAI imports of four modules below. The headers were parsed in Lean and their source bytes checked against Git blobs. The isolated Lake manifest restricts the upstream pinned manifest to Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` and its eight pinned dependencies. Their revisions match the upstream manifest. No module in this slice directly imports a package elsewhere in that manifest. The cache supplies the Mathlib and associated dependency artifacts. All 93 distinct OAI source modules in the union were built from source with warnings as errors.

| Target under `OAI.NumberTheory.Langlands` | OAI modules including root |
| --- | ---: |
| `Explicit.Recurrence` | 48 |
| `Explicit.Uniqueness` | 53 |
| `FundamentalCurve.Wave.Spectral` | 12 |
| `ArithmeticIntersections.ModeSpectral` | 46 |

The 80 external import names and exact source blob IDs appear in [the receipt](slice-receipt.json). The combined build completed with 3,324 jobs. Separate `leanchecker -v` replays checked the selected upstream target declarations, including `Explicit.Returns`, and the three downstream test modules. Replay uses the imported environment. Fresh replay of the full Mathlib dependency closure and the entire OpenAI formalization remains outstanding. The upstream repository was kept read-only. All locally authored modules are outside Curvy's Lake library, under the upstream compiler and pins.

## Exact compiled chain

The statements and body references now come from elaborated constants in the isolated build.

- `Explicit.recurrence` takes spectral, analytic and discrepancy hypotheses through the projection `Recurrence.eq`. Its body reaches `Explicit.returns`. The latter reaches both `returns_phase` and `returns_series`. The inspected reachable reference graph has 55,419 declarations, including foundational and Mathlib declarations.
- `Explicit.uniqueness` has a body reference to `Explicit.recurrence` and uses `Recurrence.eq`. Its reachable graph has 55,771 declarations. Its **first-prime discrepancy summability, bounded coefficients, shift range, analytic law and spectral expansion** are explicit inputs. It gives equality on smooth compact tests and equality of the prime coefficients.
- `IsSpectrum.modeWave_isSpectral` constructs an `Explicit.IsSpectral` witness from an existing `IsSpectrum` witness. In `ArithmeticIntersections/ModeZ.lean` the growth and lower mass for the frequency bound come from `hs.pair ρ` and `hs.mass`. The weight in the normalized mode is the negative real mass of its singleton. In `RepZDefs.lean`, the measure is normalized by $\dim(\rho)/(2\pi)$, then summed with representation multiplicities in `repZ`. The weighted summability exponent in the expansion is two. The [direct compiled mode walk](mode-root-path.txt) has 54,979 reachable declarations and confirms body references to the bound, expansion and summability lemmas, with a type reference to `Explicit.IsSpectral`. The wave sign is poles minus the frequency integral, as already documented.
- The locally authored theorem `CurvyAudit.modeNoPointShift` has a direct body reference to `IsSpectrum.modeWave_isSpectral` and to `CurvyAudit.noPointShift`. It reaches `Explicit.recurrence` through `positiveAgreement`. Both `IsSpectrum` and `ExplicitData.IsAnalytic` occur in the elaborated graph. The graph has 58,617 reachable declarations.

The graph walker follows type, body and constructor references in private kernel import mode. Even a body edge can include a reference in a binder type or an unused argument. These are reproducible syntactic dependencies, with no claim of semantic minimality. Both this check and the axiom reports reject added axioms at the selected roots.

This supports a more precise statement of the role of the upstream recurrence argument. `returns` uses the meromorphic logarithmic law and a discrete real-frequency expansion to find common phase returns. The right-tail control and reflection are used in that argument. It handles the meromorphic side by its band argument, beyond the finite-exponential abstraction in PR #24. The guide's earlier finite Galois counting input has **not** thereby been eliminated. The next missing compiled link is how `ArtinCompare` obtains and uses its `IsSpectrum` argument on the way to `Tower.time_calibration`, and, ultimately, how the constructions that produce those witnesses use previous global spectral information. `HaveReg.proved` is a much larger dependency closure, with 10,078 OAI imports at this revision.

## New conditional Lean results

[RecurrenceBridge](RecurrenceBridge.lean) proves the following consequence of the compiled upstream recurrence lemma. Write $D$ for explicit data and $E$ for a functional on complex time tests. Suppose:

1. `D.IsAnalytic` supplies a meromorphic, reflected, simple-pole logarithmic law agreeing with the Euler expansion to the right.
2. `IsSpectral E` supplies the hermitian functional and its finite polar part plus weighted-summable real-frequency series.
3. $D.\operatorname{trace}(f)=E(f)$ for every smooth compactly supported $f$ whose topological support lies in $(0,\infty)$.

Then $D.\operatorname{trace}(f)=E(f)$ for every smooth compactly supported $f$. The proof instantiates `HasDiscrepancy` with the zero atomic mass and the zero measure. Its diffuse-limit field follows because any putative limit of the zero mass sums is zero on every smooth compact test. Shrinking tests have compact support eventually, so this applies to them. Now the actual `Explicit.recurrence.eq` gives the conclusion. This result is conditional on both global hypotheses, and the positive-time assumption concerns all such tests, beyond any finite prime window.

In particular, an offset $D.\operatorname{trace}(f)-E(f)=c f(0)$ forces $c=0$ under those hypotheses. The proof uses an actual smooth compact bump with $f(0)=1$.

[ModeBridge](ModeBridge.lean) obtains both implications for the upstream `modeWave` with a supplied `IsSpectrum S h` witness, a type $\rho$ and the analytic hypothesis. It does not construct the witness or the analytic law. In the discriminant-229 example the desired application would take explicit data for the standard two-dimensional representation, correct fixed line at 229 and conductor and real shifts. Curvy's class character and local determinant facts do not establish the global hypotheses of this lemma. No analytic location or positivity claim follows.

### Adversarial control

[ShiftControl](ShiftControl.lean) defines the competing functional

$$
E_c(f)=D.\operatorname{trace}(f)-c f(0).
$$

Lean proves positive-support agreement unconditionally and, for $c\ne0$, gives a smooth compact test at which full agreement fails. Given the analytic law, it proves that this shifted candidate cannot satisfy `IsSpectral`. These controls explicitly show the need for the global spectral hypothesis. The algebraic ambiguity from PR #24 is consistent with this stronger conditional theorem.

The first Curvy finite window already provides a low-support numerical error bound on a related corrected zeta residual. Windows around positive prime returns cannot alone prove the all-test agreement hypothesis. In particular, no spectral cutoff or multiplicity identification is transported to an upstream mode. The Guinand–Weil manuscript concerns Curvy's unconditional results and is unchanged.

## Reproduce and verify

From this directory, set MATH to a read-only checkout with the source modules and pinned manifest, LEAN434 to the official compiler directory, and BUILD to a new absolute directory (outside MATH and Curvy). Use the pinned source revision above. The driver checks compiler, source revision, full upstream manifest digest and all source blob IDs. Its setup mode copies the exact 93 files, fetches shallow pinned dependencies and writes the minimal Lake configuration. The actual run used an isolated build directory with a symlink to the pinned OAI source directory, verified by the same driver.

```sh
set -eu
export PATH="$LEAN434/bin:$PATH"
python3 -B slice.py plan "$MATH" > /tmp/slice-plan.json
python3 -B -O slice.py plan "$MATH" > /tmp/slice-plan-repeat.json
cmp /tmp/slice-plan.json /tmp/slice-plan-repeat.json
python3 -B slice.py setup "$MATH" "$BUILD"
python3 -B -O slice.py audit "$MATH" "$BUILD" > /tmp/slice-receipt.json
cmp slice-receipt.json /tmp/slice-receipt.json
```

Audit mode checks the isolated project, source bytes and dependency revisions, downloads only the needed Mathlib cache closure, builds the four concrete upstream modules, then compiles all three test modules with warnings as errors. It checks 14 axiom reports (eight locally authored theorems and six upstream theorems) and replays eight modules. It also checks the four compiled declaration walks. The allowed axioms are exactly propext, Classical.choice and Quot.sound. Missing paths, theorem roots, source files, axiom reports or failed replay cause the driver to fail, including under Python optimization.

For the direct mode-root reference walk, run in BUILD (with AUDIT pointing to this directory).
```sh
A=OAI.NumberTheory.Langlands.ArithmeticIntersections
L=OAI.NumberTheory.Langlands
lake env lean --run "$AUDIT/Paths.lean" "$A.ModeSpectral" \
  "$A.IsSpectrum.modeWave_isSpectral" "$A.IsSpectrum.modeZ_bound" \
  "$A.IsSpectrum.modeWave_expansion" "$L.FrequencyBound.summable_weight" \
  "$A.IsSpectrum" "$L.Explicit.IsSpectral" > /tmp/mode-root-path.txt
cmp "$AUDIT/mode-root-path.txt" /tmp/mode-root-path.txt
```

No upstream Comparator result, complete Hecke RH body, height spectrum construction, Artin calibration closure, or ordinary RH proof chain has been replayed in this run. The #22 Curvy full clean gate still applies to the unchanged Curvy library, scripts and pins. Run the actual `ArtinCompare` and `Tower.Calibration` slices next in the same pinned isolated setup if space permits. Do not promote the comparison to an independence claim without tracing the production of its spectral hypotheses.
