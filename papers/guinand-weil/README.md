# Finite windows and graded traces for the Guinand–Weil explicit formula in Lean 4

[Read the manuscript](guinand-weil.pdf) · [LaTeX source](guinand-weil.tex) · [Window theorem](../../Curvy/GuinandWeilWindows.lean) · [Declaration report](../../scripts/audit_guinand_weil.lean)

This review draft concerns the Riemann zeta function. It has no assigned byline. The analytic and geometric baseline is [f611027](https://github.com/LadyElinor/Curvy/tree/f611027ce791263c920f18dd6f40a99657607f14). Use the checkout containing this README for the new finite-window corollary.

## What to check first

The third row of Table 1 detects a repeated prime with primitive weight. The fourth row tests a composite that is not a prime power. Both statements concern a zero sum with its exact real-place and pole corrections removed. The new theorem bounds the error for every real height at least one, inclusive of zeros on the cutoff. Its proof uses the existing unconditional zero tail and exact support identities. It requires no enumeration of zeros.

The geometric comparison allows the integer depth of each return to vary separately. It proves convergence of sums of finite matrix traces. The theta symbol agrees with regularized completed zeta. This identification is essential to the proof. No independent global spectrum, positivity theorem, RH consequence or extension to the cubic Hecke completion is asserted.

## Claim concordance

Curvy declaration names below are relative to `Curvy` unless otherwise indicated. Numbers refer to the checked-in PDF. Use the linked files to inspect definitions as well as theorems. The report prints 67 declaration types and the axiom dependencies of five principal theorems. An additional 35 supporting declarations can be inspected using the command below.

| Paper | Definitions and results |
| --- | --- |
| §1.2, external comparison | OpenAI [WeilFormula.formula](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/NumberTheory/Langlands/WeilFormula/WeilAPI.lean), [implementation](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/NumberTheory/Langlands/WeilClosure.lean), [test class](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/NumberTheory/Langlands/IsWeilTest/WeilTestDefs.lean), [two halves of the trace](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/NumberTheory/Langlands/EulerData/Trace.lean) and [order condition](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/NumberTheory/Langlands/MerUnits/Order.lean). See the [dependency audit](../../research/tensor-audit/wire-energy.md). This is a statement comparison. No specialization is imported. |
| (1), (4), complex arguments | [SpectralTransform](../../Curvy/SpectralTransform.lean) defines `angular`, `zeroPole`, `onePole` and proves `pole_sum`. [ContourTest](../../Curvy/ContourTest.lean) proves `test_eq`, `entire`, `test_line` and `inversion`. |
| (2)–(5), Theorem 1 | [GuinandWeil](../../Curvy/GuinandWeil.lean) gives `Contour.prime_integer_sum` and `Contour.guinand_weil`. [ZeroTail](../../Curvy/ZeroTail.lean) defines `Zero`, `height`, `order`, `term` and `below`. [ArchimedeanFactor](../../Curvy/ArchimedeanFactor.lean) defines `density` and `archTerm`. |
| (6), regularization | [SpectralTransform](../../Curvy/SpectralTransform.lean) gives `regular`, `regular_diff` and `pole_split`. [FiniteContour](../../Curvy/FiniteContour.lean) gives `regular_zero_strip`. |
| (7)–(8), Lemma 2 | [ZetaGrowth](../../Curvy/ZetaGrowth.lean) gives `seriesBound`, `growthRate` and `outer_bound`. [JensenCount](../../Curvy/JensenCount.lean) gives `same_order`, `count_le_divisor` and `log_count`. [StripDecay](../../Curvy/StripDecay.lean) gives `constant` and `strip_decay`. [ContourBoundary](../../Curvy/ContourBoundary.lean) gives `test_decay`. |
| (9), Proposition 3 | [JensenCount](../../Curvy/JensenCount.lean) gives `tailRate`, `count_above`, `zero_sum_unconditional` and `log_tail`. [ZeroTail](../../Curvy/ZeroTail.lean) proves `shell_from` and `finite_tail_from` for arbitrary finite subsets. |
| (10)–(11), returns | [PacketPrimeTrace](../../Curvy/PacketPrimeTrace.lean) proves the indexing and norm summability. [PrimeVertical](../../Curvy/PrimeVertical.lean) gives `packet_integral`, `prime_line`, `prime_integrable` and `prime_integral`. [SpectralTests](../../Curvy/SpectralTests.lean) gives `packetTerm` and `reindex`. Lean stores repetition $k$ as $k-1$. |
| (12), gamma and reflection | [GammaVertical](../../Curvy/GammaVertical.lean) gives `gamma_shift`, `gamma_pair` and `gamma_integral`. [VerticalComparison](../../Curvy/VerticalComparison.lean) gives `reflected` and `vertical_value`. |
| (13), finite boundary | [RectangleKernel](../../Curvy/RectangleKernel.lean) proves `kernel_boundary`. [RectangleResidues](../../Curvy/RectangleResidues.lean) proves `residues`. [FiniteContour](../../Curvy/FiniteContour.lean) gives `Clear`, `zero_principal`, `pole_principal` and `finite_formula`. |
| (14)–(15), passage to the limit | [DiskEstimate](../../Curvy/DiskEstimate.lean) proves `zero_free_bound` and `disk_estimate`. [EdgeEstimate](../../Curvy/EdgeEstimate.lean) gives `regular_bound`, `separated_exists`, `edge_estimate`, `good_rectangles` and `explicit_formula`. The last theorem discharges the inputs of `comparison_of_rectangles`. |
| (16), Table 1, Theorem 4 | [CompactPrimeTests](../../Curvy/CompactPrimeTests.lean) gives the inclusive cutoff. [ArithmeticWindows](../../Curvy/ArithmeticWindows.lean) gives the weights. [GuinandWeil](../../Curvy/GuinandWeil.lean) proves `finite_error` and `spectral_windows`. [GuinandWeilWindows](../../Curvy/GuinandWeilWindows.lean) defines `windowResidual` and `windowError` and proves `window_transfer` and `finite_windows`. |
| (17), local trace | [ResidueTransfer](../../Curvy/ResidueTransfer.lean) gives `pull`, `fixed_cell`, `transfer_trace` and `return_eq`. |
| (18)–(19), quotient and multiplicities | [ThetaSpace](../../Curvy/ThetaSpace.lean) defines the symbol and quotient. [ThetaLayers](../../Curvy/ThetaLayers.lean) gives `active_iff`, `layer_scalar`, `graded_project` and `graded_trace`. [ThetaTrace](../../Curvy/ThetaTrace.lean) proves `symbol_eq`, `point_iff`, `depth_eq`, `block_eq` and `trace_sum`. |
| (20)–(21), Theorem 5 | [TraceSymmetry](../../Curvy/TraceSymmetry.lean) gives `flip` and the four symmetrization identities. [GaussianPhase](../../Curvy/GaussianPhase.lean) identifies the corrections. [GeometryTrace](../../Curvy/GeometryTrace.lean) gives `local_parts`, `local_stable`, `trace_formula`, `joint_limit` and `trace_windows`. |

## Reproduction

Use Lean 4.36.0 (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) and the committed Lake manifest, including Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Run from the repository root. A fresh checkout starts without project build products.

```sh
lake exe cache get
lake build Curvy.GuinandWeilWindows Curvy.GeometryTrace
for file in Curvy/GuinandWeil.lean Curvy/GuinandWeilWindows.lean Curvy/GeometryTrace.lean scripts/audit_guinand_weil.lean
do
  lake env lean -DwarningAsError=true "$file" || exit 1
done
python3 scripts/check_guinand_weil.py
```

To inspect the additional proof steps, use the following Lean input.

```sh
lake env lean -DwarningAsError=true --stdin <<'LEAN'
import Curvy.GuinandWeilWindows
import Curvy.GeometryTrace
open Curvy
#check ArchimedeanFactor.completed_split
#check ArchimedeanFactor.gamma_log_deriv
#check ArchimedeanFactor.density_growth
#check ArchimedeanFactor.integrable_density
#check Contour.vertical_schwartz
#check Contour.prime_line
#check Contour.prime_integrable
#check Contour.regular_bound
#check Contour.zero_free_bound
#check Contour.grid_gap
#check Contour.Separated.clear
#check PacketPrimeTrace.primePower_injective
#check PacketPrimeTrace.primePower_range
#check PacketPrimeTrace.summable_norm_forward
#check JensenCount.count_le_divisor
#check JensenCount.quadratic_count
#check ZeroTail.shell_from
#check ZeroTail.below_finite
#check StripDecay.angular_deriv
#check SpectralTransform.angular_even
#check Curvy.hasSum_primeTestSum
#check Curvy.centeredPrimeWeight_prime_pow
#check Curvy.centeredPrimeWeight_two
#check Curvy.centeredPrimeWeight_four
#check Curvy.centeredPrimeWeight_six
#check Geometry.iterate_pull
#check Geometry.folded_eq
#check Geometry.symbol_entire
#check Geometry.graded_project
#check Geometry.flip
#check Geometry.symm_block
#check Geometry.symm_return
#check Geometry.symm_arch
#check Geometry.symm_poles
#check Geometry.local_parts
LEAN
```

Run the full gate in a fresh checkout with the pinned dependencies available. The four-worker setting is optional.

```sh
CURVY_REPLAY_JOBS=4 python3 scripts/verify.py --replay
```

The [project audit](../../scripts/audit_all.lean) checks every reachable project declaration against the axiom allowlist and checks source coverage. The script runs controls both normally and under optimization to verify that disabled assertions cause refusal. It replays every project module and the root. The finite [coefficient and matrix control](../../scripts/check_guinand_weil.py) tests an alternative integer computation, including deliberately wrong weights. It does not approximate an infinite sum. Comparing the prose to the Lean types is a separate editorial check.

Build the PDF with a standard TeX Live installation including Latin Modern, AMS packages and microtype. The tracked PDF is a reading copy. Build into a separate directory to avoid overwriting it.

```sh
mkdir -p .lake/paper
latexmk -pdf -halt-on-error -outdir=.lake/paper papers/guinand-weil/guinand-weil.tex
```

## Originality review

The review covered the classical attribution and normalization, trace interpretations and public Lean developments available on 31 December 2026. The closest formal comparisons were read at fixed Git revisions. Their proofs were not rebuilt in Curvy.

- Guinand's [1948 paper](https://doi.org/10.1112/plms/s2-50.2.107) and Weil's 1952 Lund article are historical references. The normalization comparison uses the actual statement and proof note of [Carneiro, Chandee and Milinovich, Lemma 5](https://arxiv.org/html/1309.1526v1). The lemma uses RH for its ordinate notation and gives the unconditional complex argument in the proof.
- [Zeta23, definition of EF_lit](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/zeta23/Zeta23/ExplicitFormula.lean) uses complex twice continuously differentiable compact tests. [The concrete proof](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/zeta23/Zeta23/WeilEF/Main.lean) supplies the zeta configuration. The same project has [effective estimates](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/zeta23/Zeta23/WeilEF/Effective.lean). Neither formalization of the formula nor effectiveness in general can serve as a priority claim.
- [RvMBridge4](https://github.com/DrMurphyIsIn/riemann-hypothesis-lean/blob/ac833abd340656407ddb4b3eaf3efb6087c2acfe/telperion/examples/rvm_bridge/lean/E6Bridge4.lean) imports Zeta23 and supplies a smooth complex-test result with integrability and `HasSum`. The commonly used Fourier conventions, multiplicity accounting and unconditional convergence all have close precedents.
- [Connes](https://arxiv.org/abs/math/9811068) and [Meyer](https://arxiv.org/abs/math/0412277) supply context for the spectral question. The construction here works with diagonal graded blocks and finite residue matrices. Its joint limit is a comparison of sums.

The defensible paper contribution is the reproducible combination of these constructions and an explicit, height-uniform specialization to four support windows. The new Lean proof is a short corollary. This review establishes substantial overlap and does not establish priority or a journal's threshold for novelty.

### Arithmetic tensor curve comparison added 31 December 2026

The revised Section 1.2 and reference to Family 389 compare (11) against [Paper IV, full trace formula](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/IV/paper.tex#L2533-L2543). The negative sign applies to the pair of orientations. Neither this weight nor interpreting a trace spectrally is a novelty claim. The [source audit](../../research/tensor-audit/) distinguishes the two Lean routes, the guide's historical inputs and the limits of the comparison. Theorems 1–5 and their Curvy proofs are unchanged. No upstream result is imported.

### Follow-up audit, 1 January 2027

The separate pinned upstream slices now compile selected recurrence, Artin comparison and tower calibration declarations, including conditional character trace and normalized frequency compatibility. See [the tower audit](../../research/tensor-audit/tower-calibration.md) and its verification boundary. These are checks of upstream implications with explicit interface inputs, not independent replays of the complete RH or Hecke RH roots, and nothing is imported into the proof of Theorems 1–5. A finite comparison of sums in Curvy still does not identify the two global spaces or transport their spectral cutoffs. The manuscript text, claim concordance and PDF remain unchanged.

The [modes/wave follow-up](../../research/tensor-audit/modes-wave.md) independently builds the actual spectral-energy and wave constructors and formalizes a distinction between omitted fixed probability labels and time-indexed full Artin returns. For the S3 rank-two ramified example, normalized fixed-label sixth returns equal one, whereas the actual inertia-averaged Artin return equals one half. This concerns the separate arithmetic-curve comparison, not the zeta formula in the paper. No new manuscript theorem or originality claim is warranted; the claim concordance and PDF are unchanged.

The [arithmetic tilt follow-up](../../research/tensor-audit/tilt-convolution.md) independently checks the actual upstream closure upgrading ordinary to tilted slope convolution in a full category with an infinite coprime road. The new uniform call-payoff comparison and bounded-strike counterexample concern a different test class from the manuscript. They neither modify its proven finite windows nor identify them with the upstream harmonic spectrum; no manuscript theorem, originality, claim-concordance or PDF change is warranted.

The [height-anchor follow-up](../../research/tensor-audit/height-anchor.md) checks actual source/stage alignment and the finalization from an affine height law to spectral energy. Agreement of normalized slot prices on all subcritical profiles at one width suffices under quadratic homogeneity; approximate errors may amplify after inverse scaling. Curvy's finite spectral windows are not these height-price comparisons. No theorem, priority claim, claim-concordance entry or PDF revision follows from this isolated result.

The [trivial-mode audit](../../research/tensor-audit/phase-zeta-mass.md) relates the upstream atomic measure to analytic orders at points on the critical line, conditional on a compatible phase. It uses the same positive Fourier argument and the opposite sign for the spectral sum. The finite windows here include the full open strip. A comparison restricted to the line leaves the complementary sum in the error bound. This separate Lean 4.34.1 check changes no claim or dependency of the manuscript.

### Explicit formula comparison, 2 January 2027

OpenAI's Lean library also provides a general signed-order formula with a `HasSum` conclusion. The [energy and horizon audit](../../research/tensor-audit/wire-energy.md) records its place in the proof of the prime distribution input. The comparison reinforces the originality boundary above. The contribution claimed here concerns the specific finite-window estimates and their connection to the graded traces. No priority claim is made for formalizing the explicit formula. Theorems 1, 4 and 5, Lemma 2, Proposition 3 and the equation numbering are unchanged.
