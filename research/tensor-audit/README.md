# Which RH source paths does the Hecke comparison reach?

**31 December 2026.** At [openai/math a2bbc6fd](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185), the Hecke solution and the extended RH solution share **zero OAI source modules** in their transitive imports. The Hecke solution reaches a separate spectral specialization to ordinary RH. It also reaches an Artin comparison used in scalar time calibration. The distinction matters when interpreting the guide's account of prior inputs.

This is a source audit. The two import graphs meet at 298 external module names. No inference of mathematical independence, correctness of the upstream proofs or zero location follows. No external theorem enters Curvy.

## Reproduce the measurement

Use a separate checkout of [the source](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean), with the contents of `lean/OAI`, both Comparator JSON files, `lean-toolchain` and `lake-manifest.json` under `lean/`. Keep it read-only during the audit. Use the official Lean 4.34.1 release (compiler commit `5045d0056413266e57c625dcd7c365b10e377c52`). Curvy itself stays on 4.36.0. No Lake update or cross-version imports are needed.

From the Curvy root, with absolute paths in MATH and LEAN434, run

```sh
set -e
export PATH="$LEAN434/bin:$PATH"
python3 research/tensor-audit/check.py "$MATH" > /tmp/imports.json
cmp /tmp/imports.json research/tensor-audit/receipt.json
python3 -O research/tensor-audit/check.py "$MATH" > /tmp/imports-repeat.json
cmp /tmp/imports.json /tmp/imports-repeat.json
```

The [driver](check.py) verifies the Git revision, manifest digest, compiler revision, the two solution module names and their configured axiom lists. The manifest pins Mathlib to `d13f23b723b8a846827a245b89c10fc7d3f11612`. The driver compiles [Headers.lean](Headers.lean) with warnings as errors and checks the reported axioms of its entry point against propext, Classical.choice and Quot.sound. It runs `leanchecker -v Headers`. This standalone executable uses only Lean's own parser libraries. It is outside Curvy's Lake library.

For every reached module the fast import parser and the ordinary header parser must agree on module mode and the ordered imports including modifiers. The scanner follows OAI names only. The driver checks each scanned file against its blob ID from the pinned Git tree. It counts distinct directed module pairs, collapsing repeated imports and treating external names as leaves. A root counts itself. The header digest in the [receipt](receipt.json) retains order and repetitions of names, while Git checks cover all source bytes. The overlap arrays give shared internal modules followed by shared external names. Tests include nested comments, a fake import in a string, public and meta imports, an injected shared path, a missing file, a changed blob and duplicate or incomplete rows. The checks remain active under Python optimization.

| Root in receipt | OAI modules | Internal edges | External names |
| --- | ---: | ---: | ---: |
| ordinary | 1,081 | 2,599 | 438 |
| extended | 1,082 | 2,602 | 438 |
| hecke | 13,814 | 46,462 | 1,159 |
| strip | 13,808 | 46,448 | 1,156 |
| package | 13,176 | 44,558 | 1,120 |
| harmonic | 313 | 568 | 158 |
| count | 13,181 | 44,577 | 1,123 |

The union contains 14,900 OAI files. The two runs produced byte-identical JSON (SHA-256 `4ee64c086ccab9355ae6ea44b8e0715df65ed9f6265b3b828f28183202496b91`). The root names, overlap counts and shortest example paths are in the receipt. The upstream branch still pointed to the pinned commit on inspection. Review [history](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/history.md) again before comparing another revision.

## Reading the dependencies

**Ordinary RH.** The [extended Comparator configuration](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/ComparatorChallenges/ExtendedRiemannHypothesis.json) selects `FormalConjectures`. Its [Main module](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Main.lean) applies the rational specialization to `dedekindZeta_criticalLine`. The latter calls `critical_line_of_comparison` with a prime target, digit primes and upper and lower comparison estimates. The named target is Mathlib's RiemannHypothesis. A challenge statement with a placeholder is distinct from the solution selected by the JSON.

**Hecke RH.** The [Hecke configuration](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/ComparatorChallenges/HeckeRiemannHypothesis.json) selects the Langlands challenge solution. Its body invokes `heckeGRH`. The adapter `HeckeFront.of_openStrip` consumes `heckeGRH_and_OpenStrip`. In [ZerosAndOpenStrip](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/NumberTheory/Langlands/HeckeLFunctions/ZerosAndOpenStrip.lean), `hecke_analytic` obtains a valid base and tower and takes the Hecke field of the tower's spectral package. The same file contains `riemannHypothesis_spectral` by trivial-character specialization. This file is in the Hecke graph. That fact does not make the ordinary specialization an input to its own generalization.

**Multiplicity and calibration.** In [HeckeLaw](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/NumberTheory/Langlands/HeckeChar/HeckeLaw.lean), the eigenspace is specified by the action with the character and time twist at **minus** t. Its complex dimension defines m(t). The law then compares the order at 1/2 + it with m(t). The tower's `CountingZeros` imports `SpectralPackage` and specializes to Dedekind zeros. The Hecke root does not reach `CountingZeros`. These are separate applications sharing 13,177 OAI modules.

There is a positive dependency to investigate. [HaveRegClosure](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/NumberTheory/Langlands/FundamentalCurve/HaveRegClosure.lean) supplies `ArithmeticIntersections.artinComparison` in `Tower.calibrated`. [Calibration](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/NumberTheory/Langlands/FundamentalCurve/Tower/Calibration.lean) uses the trivial representation and explicit trace data. [ArtinClosure](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/NumberTheory/Langlands/ArithmeticIntersections/ArtinClosure.lean) invokes finite Artin theory, Artin theory and explicit uniqueness. This is a more precise audit target than looking for an import named RH. An import, or an instance in scope, can be unused by an elaborated proof.

## Reading the papers against Curvy

We examined relevant passages of the [guide and Papers I–IV](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026) and the [formal scope](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/docs/389.md). This is a comparison of definitions and stated results, not a review of every proof.

- The guide (lines 375–490) describes averaging independent placements in a height completion, an isometry with harmonic sections and multiplicities constrained by degrees. The normalized pullback rescales by the inverse square root of the degree scale. The guide explicitly credits earlier Dedekind RH and Artin holomorphy in the finite Galois count. That historical dependence is compatible with the absence of an import of the older solution module.
- Paper I (from line 17166) recovers local weights from section costs. Paper II (from lines 696, 21689 and 22485) treats the height norm, harmonic sections and comparison with the classical explicit formula. Curvy instead identifies its theta symbol with regularized completed zeta before comparing the graded blocks. Equality of test values alone cannot identify these two spaces.
- Paper III (from lines 10052 and 14542) separates a surjection onto inertia from identifying the inertia group. Paper IV (lines 650–707) sums contributions of equal time and gives a conductor induction rule. For the proposed unramified one-dimensional class character over the quadratic field of discriminant 229, that rule predicts a rational conductor exponent one at 229 from the discriminant contribution, with zero relative contribution. This is a consistency check against Curvy's fixed line and completion. It supplies no all-prime reciprocity proof.
- Paper IV (lines 2533–2543) subtracts both oriented prime samples. In the rational trivial case the samples at the second return of 2 each have magnitude coefficient log(2)/2. For even tests the signed sum is −log(2) g(log 4), with no atom at log 6. A test reaching zero must retain the real-place correction and any conductor term. Apply Curvy's [finite windows](../../Curvy/GuinandWeilWindows.lean) only to its own corrected zeta sum. Transport to another finite spectral cutoff would require an identification preserving multiplicities and heights.

**[Scalar calibration follow-up](calibration.md).** The written proof uses one bump. Five standalone Lean results locate the scalar ambiguity and isolate a sufficient recurrence condition.

**[Compiled recurrence and mode slice](spectral-slice.md).** Actual upstream recurrence, uniqueness and mode expansion modules compile in an isolated pinned 4.34.1 library. Eight conditional and adversarial corollaries clarify the remaining IsSpectrum and analytic hypotheses.

**[Compiled Artin comparison and ramified interface](artin-comparison.md).** The actual ArtinCompare and tame contact modules compile under the pinned upstream toolchain. Nine conditional Lean corollaries and exact permutation controls identify the rank-two ramified return coefficient, tame conductor exponent and real shifts, retaining the independent arithmetic and spectral hypotheses.

**[Compiled tower calibration and trace transport](tower-calibration.md).** Actual calibration, level-spectrum, wave construction and regularization bump declarations compile. Nine local theorems separate conditional height and analytic inputs from compatible Artin character traces and normalized frequency masses. The source-only closure targets remain clearly distinguished.

**[Compiled modes and wave constructors; ramified fixed-law obstruction](modes-wave.md).** The actual modes and wave closure proofs compile and replay. Eleven local theorems isolate their energy inputs, normalized mass and omitted-label invariance. Four more prove that a fixed probability law on S3 cannot supply the standard ramified Artin return at the sixth power, and that the ramified prime must be omitted in the raw model under the full Artin comparison. The full time-indexed law is not obstructed.

**[Compiled arithmetic tilt closure and information boundaries](tilt-convolution.md).** Actual canonical specialization and tilted tensor convolution compile and replay. The full category already includes ordinary tensor convolution. Ten new local theorems isolate the infinite coprime road, weighted step budget, conditional wave interfaces, joint call-payoff stability, and nonidentifiability from bounded strike probes. The finite-road obstruction concerns this constructor only.

**[Compiled height alignment and normalized price anchor](height-anchor.md).** Actual TransferHeight, KernelAlignment and StageTransfer compile and replay. Thirteen new theorems isolate the normalized affine term (including infinity), exact all-profile anchor transfer using quadratic homogeneity, finite error scaling, and conditional spectral-energy/regularity finalization. The actual phase construction and rank/row interfaces remain inputs; finite window agreement is not a whole-profile anchor.

**Next check.** Audit actual rank, row, aligned-stage construction, countability and Artin closure inputs that supply the calibration premises. Distinguish use of a theorem from mere availability in the environment. For each solution separately build with the pinned dependencies, check selected statement equality and axioms, and replay the proof terms. Those upstream builds and Comparator runs are outstanding. This audit does not import a zero count into Curvy, prove a comparison morphism, or change the inverse-limit obstruction in PR #21.


### Rank, row and aligned-stage checkpoint

See [rank/row and aligned-stage audit](rank-row-stage.md) for the actual rank closure, the finite-horizon test and the pinned source dependency map for the stage. The follow-up full rank/row gate passed: 23 axiom reports, fourteen exact-module kernel replays, seven actual compiled dependency paths. The earlier partial receipt remains historical. The aligned-stage construction is still source-only; the next targeted build inputs are listed in the report.
