# Actual height alignment and the normalized anchor comparison

1 January 2027. Follow-up to [arithmetic tilt](tilt-convolution.md).
Upstream [openai/math a2bbc6fd79ca59f967fa6599169d1e688ca75185](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185).
Curvy base: draft #29, `a2c56eeb9415aa2e9c3dce88044677a70e99ffcc`,
tree `95386c5b592bfe0068c18fcb76083925d0667452`.
Read-only upstream source; exact isolated compiler, not a change to
either project's toolchain.

## What the actual closure does

[Paper I, Width independence](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/I/paper.tex#L15578-L15613)
states the normalized affine formula for a bounded Borel profile of bounded
time support. Its energy is evaluated on the weighted signal, not on an
unweighted time profile. The stated width-independent excess may be
infinite. The paper's proof compares stable slope-cut families, rather
than deriving the excess from a finite list of local return coefficients.
This audit uses the actual Lean API and the actual two transfer modules;
it does not replay the separate epoch/stabilization existence proof.

Under `lean/OAI/NumberTheory/Langlands/ArithmeticIntersections/`:

1. `KernelSource.lean`: the source height at a nonnegative width is
   the negative kernel degree in extended nonnegative units divided by
   the tape multiplier. The source is **data** (width-indexed kernels),
   not a list of Euler factors. `Tape/Label/InterpolationLabel.lean`
   defines the kernel using rectangle rank inequalities and the greatest
   admissible cut. Regularity is rationality of the slot kernels at all
   boxes and widths.
2. `Energy.lean` and `HasHeightLaw/HeightLaw.lean`: for a profile f
   and width w strictly larger than its mass, the exact formula is

       H(w,f) = ofReal((w - mass(f)) * moment(f)) + E(f.signal).

   The height law also supplies lower semicontinuity, Jordan recovery,
   semienergy laws (including quadratic homogeneity), and the upgrade
   to full energy when tiny positive finite-energy bumps exist. The
   finite affine term may be cancelled without excluding infinite E.
   In contrast, converting an infinite height with toReal discards its
   infinity status.
3. `KernelAlignment.lean`: the actual theorem
   `KernelSource.Good.align_law` assumes a good source, the kernel and
   recovery interfaces, a height law for the other system, positive
   reference width u, and equality of the two entire price functions
   at u. Its internal `from_anchor` uses the scalar u/w and height
   covariance for lower semicontinuous profiles; `viaLower_eq` uses
   recovery and lower semicontinuity separately for the two sources
   to extend to arbitrary profiles. The proof is not based on agreement
   of just finitely many profiles. The source pair comparison
   `align_pair` similarly uses the kernel comparison and recovery.
4. `Tape/Label/Phase/StageTransfer.lean`: `Phase.align` obtains an
   energized stage via the `Energization` interface, then matches
   one slot at epoch zero. The required price is
   **ofReal(p.size) times** the stage's gauge of its slot, not the gauge
   alone. The equality is for *every* profile, and the original source
   height already divides by the tape multiplier. The proof reuses
   `align_law`, canonicalizes energy, and transports every admissible
   slot price (including the zero cost in the mass-saturation branch).
   It assumes the stage and its indiscernibility, source/kernel/recovery
   and energization interfaces, and rank; it does not construct the stage.
5. `Tape/Label/TransferHeight.lean`: given the affine height, rank and
   phase separation give positive finite bumps in every identity
   neighborhood. A slab and regularity give the finite energy cap.
   `canonical` obtains an actual full energy, then selects an energy
   satisfying the affine law by classical epsilon; any choice is forced
   on profile signals. `finalize_phase` invokes `Phase.mixed_of_energy`
   from `Tape/Label/ContactPrice.lean`. It uses rank, row and global
   excess-payment laws, sparsity of omitted places and the pushforward
   probability law. This yields `IsSpectralEnergy` and equivalence of
   finite energy and regularity. In `eventually_addContacts_submod`,
   a finite set of retained primes is paid for by the global excess
   bound. Local rank deficiency is the multiplier times the contact
   difference B(f sup g)+B(f inf g)-B(f)-B(g), with a **positive**
   correction in the corrected height. `HasMixed.of_contacts` uses
   finite support of contact contributions and cancels the common
   moment term. This is not a consequence of matching the local
   Euler factors.
6. **Not yet replayed:** `Tape/Label/Phase/TransferProof.lean` constructs
   an aligned stage using actual reversed wires, the epoch stage and
   several closure instances. `HaveTapeTransfer/ClosureTransfer.lean`
   calls that stage theorem and then the finalization checked here.
   Thus the upstream height identification is conditional on concrete
   global arithmetic realizations and comparisons at this slice.
   There is no import of a named OAI CountingZeros, HeckeLFunctions or
   RiemannHypothesis module in the new TransferHeight/StageTransfer
   source graphs; that is a header-only observation, not a statement
   about the full roots or their historical inputs.

## Checked comparisons

The new module `HeightAnchorBridge.lean` has no `HaveTapeTransfer`
instance premise. It uses the actual alignment/finalization proofs when
claimed, not their conclusion as a hypothesis. The remaining interfaces
are visible in its types.

| Checked declaration (CurvyAudit) | Exact scope |
| --- | --- |
| energy_at_width | Cancel the finite affine term at an admissible width in ENNReal, even when the input is infinite. |
| height_eq_iff_energy | Common-width equality is equivalent to equality of the two energies on that profile. |
| height_cross_width | At unequal admissible widths, cross-add the other affine term; raw heights are not comparable without correction. |
| energy_eq_of_profile_anchors | A common admissible width may depend on the profile. Agreement at each such width gives equality on all profile signals. |
| energy_eq_of_fixed_anchor, heights_eq_of_fixed_anchor | Two height laws, exact agreement on ALL profiles of mass below a positive anchor width, give equality of energy on all profile signals and height equality at EVERY admissible width. |
| finite_height_error, scaled_height_error | Finite normalized errors are independent of common width; on scaling a profile by c the affine-cancelled energy difference is scaled by c² in real units. Both anchor heights must be finite to claim a finite-height comparison. |
| coordinate_anchor_blind | Two nonnegative quadratic forms agree on each coordinate axis but not on a mixed vector. This is a toy counterexample to a finite probe replacement, not a pair of upstream height laws. |
| phase_from_height, canonical_energy_eq, regular_iff_height | Given the explicit height law and phase, actual closure yields spectral energy and finite/rationality equivalence; canonical value is forced on profile signals and regularity equals finite height at an admissible width. |
| phase_from_stage_anchor | Actual `Phase.align` and `finalize_phase` compose, using the displayed whole-slot normalized price condition, stage/indiscernibility, source/kernel/recovery/energization, rank/row and excess assumptions. |

The fixed-width comparison is useful for a **candidate comparison map**:
even if two systems share the profile domain, it must preserve normalized
whole-slot height (including the multiplier and gauge-size factors), or
some equivalent sufficient data. With both affine and homogeneous
height laws, choose c = u/(mass(f)+u). Then c times f has mass < u and
c>0. Its energy equality cancels c² even when the energy is infinite.
For finite, approximate comparisons the error on the scaled profile is
c² times the original error, so a uniform small anchor error is not a
uniform error on arbitrary profiles after division by c². No estimate
uniform in mass is inferred. For two different domains, these formulas
require a separately justified map preserving the mass, moment,
profile-to-signal weighting and homogeneity. Equality of energy is a
necessary comparison target here; it is not an intertwining isomorphism
of harmonic spaces or an equality of spectral cutoffs.

The finite prime and finite height window controls in Curvy are distinct
test classes. The verified window signs/orientations and local factor
at 229 are unchanged. A finite-window trace error is not an error on
every normalized height profile, and not a uniform bound under unbounded
rescaling. To use either as an anchor the relation between the tests and
height functions must be established. No such map has been constructed.

## Independent adversarial controls

`height_anchor_controls.py` uses rational two-coordinate profiles and
quadratic scalar energies, not a simulated upstream tape or stage.
It checks the affine formula at unequal widths, whole-price normalization,
width-independent differences and quadratic scaling exactly. The sign
and multiplier mutants are explicit. Both the equal-slope test and the
below-mass branch can agree when the two energies differ. Coordinate
tests alone do not see mixed terms (4 versus 2 at (1,1)). The top/zero
probe guards against treating ENNReal.toReal as injective. Contact
rectangles independently test the positive correction sign against an
unpaid positive cross term. The toy contact height is an algebraic
defect calculation, not an actual nonnegative tape height.

## Reproduction and verification

Base receipt SHA-256 verified before this run:
`tilt-receipt.json` `7a0994c54b69c5002b5ef64086a573a51218e90cb11c998aae5cd67c6ac8d469`.
The upstream remote head was unchanged, with tracked source clean.
The exact separate Lean 4.34.1 compiler commit is
`5045d0056413266e57c625dcd7c365b10e377c52`, Mathlib
`d13f23b723b8a846827a245b89c10fc7d3f11612`, dependency revisions
and manifest SHA-256 `b0848e3682e0e50761a717d4ea92a40321db8d695a22d3790b3e8b8b13814168`
are checked by the unchanged prior driver.

From Curvy root with the pinned compiler on PATH, read-only checkout
MATH and isolated build BUILD (use the driver's setup for a fresh build):

```sh
python3 -B research/tensor-audit/height_anchor_slice.py plan "$MATH" > height-anchor-plan.json
python3 -B -O research/tensor-audit/height_anchor_slice.py plan "$MATH" > height-anchor-plan-opt.json
cmp height-anchor-plan.json height-anchor-plan-opt.json
python3 -B research/tensor-audit/height_anchor_slice.py audit "$MATH" "$BUILD" > height-anchor-receipt.json
python3 -B research/tensor-audit/height_anchor_controls.py > height-anchor-controls.log
python3 -B -O research/tensor-audit/height_anchor_controls.py > height-anchor-controls-opt.log
cmp height-anchor-controls.log height-anchor-controls-opt.log
```

The targeted TransferHeight build succeeded in 2,982 jobs; the
additional StageTransfer/KernelAlignment build succeeded in 3,044 jobs.
The combined graph reaches 1,064 upstream source blobs (110 new
relative to #29) and 385 external names. Combined build: 5,073 jobs.
The private helper `Semienergy.dilate` is not import-public. A first
probe for that helper as a public constant correctly failed; the
audit uses public roots including `align_law` whose dependency walk
follows private bodies to the public homogeneity lemma. No assertion
or axiom checker was disabled.

[Machine receipt](height-anchor-receipt.json), SHA-256
`97734e51c8a50acd243caa610a79753d078337bcaafdb74af4d528df10c79f1f`:
25 exact axiom reports (12 upstream, 13 local), eight kernel replays
and seven body/type/constructor reference walks. All roots depend
only on propext, Classical.choice and Quot.sound. In particular, the
`phase_from_stage_anchor` walk reaches actual `Phase.align`,
`KernelSource.Good.align_law`, `finalize_phase`, and the projections
`Energization.exists_energized`, `HaveTapeRank.result` and
`HaveTapeRow.result`. The latter are still explicit interfaces in
the local theorem, not the actual closure proofs. The finalize walk
reaches the actual fee identity and `HasMixed.of_contacts`; the canonical
walk reaches the private tiny-bump and finite-regularity arguments.
The fixed-anchor price proof reaches the public quadratic profile
homogeneity theorem. All source checks and builds used the exact
pinned config with warnings as errors; local modules used
`-DautoImplicit=false -DwarningAsError=true`. The normal and optimized
plans match byte-for-byte.

The finite controls passed with byte-identical normal and optimized
output:

```
PASS 432 affine probes, 432 finite errors, 432 scaled errors; 270 multiplier, 405 subtraction sign, 405 slope-only, 405 threshold mutants; 8 axis probes, mixed 4/2, top/zero control; 768 contact rectangles, 216 unpaid, 216 wrong-sign mutants
```

All 34 existing Curvy independent controls passed with required
optimization refusal, using the `CONTROLS` list of the unchanged
`scripts/verify.py` (each `python3 scripts/check_<name>.py` and
`python3 -O scripts/check_<name>.py`, checking nonzero exit, no PASS
on stdout, and the documented refusal message on stderr). The previous
Curvy integration gate is not being replaced by this check. No core
Curvy Lean module, pin, verification script, manuscript theorem,
TeX, PDF or claim concordance changed; this is an isolated research
checkpoint, not a new full Curvy integration candidate. No fresh full
gate or whole upstream RH/Hecke solution replay is claimed.

## Next dependency

Target the actual `HaveTapeRank.Rank` and `HaveTapeRow.Row` closures;
source-header plans at the same revision show 149 and 150 additional
OAI sources respectively relative to this checkpoint (counts overlap).
The aligned-stage proof and full transfer still have 1,105 and 1,106
additional OAI sources respectively, and HaveSCClosure 7,593. These
are source counts, not compiled proof results. Then check the
construction of the stage, harmonic multiplicities, and analytic
Artin inputs without conflating imported hypotheses with proofs.
The disk-constrained isolated build must remain separate from Curvy's
own toolchain and no skipped verification may be represented as a pass.
All-prime reciprocity and independent global realization remain open.
No RH, GRH, positivity or priority inference.
