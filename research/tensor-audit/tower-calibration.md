# Compiled tower calibration and conditional character transport

**1 January 2027** · [upstream revision a2bbc6fd79ca59f967fa6599169d1e688ca75185](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185) · Curvy base [PR #26](https://github.com/LadyElinor/Curvy/pull/26), head `11ea9597c62e01e01536e13eec297d25f820f29b`.

## Result and limits

This checkpoint compiles the upstream scalar calibration, level-wave and tower-wave constructors, and the final regularization bump identity under their actual interface hypotheses. It also checks conditional trace and normalized frequency transport internally in the upstream tower. It does not import any upstream theorem into Curvy's Lake library or construct a comparison from Curvy's independent inverse-limit candidate to the upstream harmonic space.

The upstream HEAD has not changed from the pinned revision. The guide's explicit statement (lines 159–162 and 464–477) that Paper I uses earlier Dedekind RH and Artin holomorphy in the finite Galois zero count remains relevant. The new compiled declarations establish implications with stated input interfaces. This does not establish independence of the **production** of every input from earlier global zero information, nor invalidate the proofs that supply the inputs in the full upstream library.

## What the calibration actually uses

The compiled `FundamentalCurve.Tower.time_calibration` takes `ArtinComparison`, `ArtinLevelAPI`, `HaveWave`, a valid base and a valid tower. It specializes to the bottom Galois field, isomorphic to the rationals. Each automorphism there equals any arithmetic Frobenius lift; this supplies its special matching argument. The proof calls:

- `ArtinComparison.spec` to obtain explicit data for the trivial representation;
- `ArtinLevelAPI.level` to supply a level;
- `HaveLevelWave.level` to produce an `IsLieWave` witness containing `IsSpectrum`;
- `HaveWave.proj` to identify the tower distribution with the projected level distribution on cylindrical tests;
- `ArtinComparison.smooth` to identify the character test with the arithmetic trace.

The compiled dependency walk resolves all six named references at this root. The theorem gives an explicit datum with zero log conductor, empty negative shifts and the single zero shift, together with equality of all smooth compactly supported time tests. This is stronger than identifying only a bump.

In `Reg.Finish.trace_bump` the real even bump is supported below the first prime time. Both prime halves vanish on it. The conductor is zero and the given gamma shift is zero, so the trace value is exactly twice the real archimedean distribution of the bump. `Reg.Calibrated` asks for this one value. The later source-only `HaveRegClosure.Tower.calibrated` constructs the ArtinComparison and ArtinLevelAPI instances and applies this argument. The full `HaveReg.proved` closure is not compiled here; it also requires enough local data, tails, and regularization laws.

## Where the level spectrum is obtained

The actual compiled `PrimeMotion.IsLevel.spectrum` in LevelSpectrum goes from a full tape witness and its phase to `Tape.Label.Phase.spectral_energy`, then `IsSpectralEnergy.spectrum`. The first projection uses `HaveTapeTransfer.result`; the second uses `ModesTheory.spectrum_energy`. The actual declaration walk follows both paths.

The energy input is not a list of spectral points: `IsSpectralEnergy` extends the energy laws with sparseness, probability, the mixed inequality and the energy cap. `HaveTapeTransfer.result` asserts a height law, that spectral-energy input, and a regularity equivalence. The `Tape.Label.energy` definition chooses an affine height energy if one exists. The existence and law come from the transfer theorem, not from the act of choosing.

`haveLevelWave_of` uses the spectrum result and `IsSpectrum.isLieWave`, which invokes `WaveTheory.construction`. Its four explicit input classes are HaveTapeTransfer, HaveTiltTrick, ModesTheory and WaveTheory. `haveWave_of` additionally takes HaveSC and glues the level waves to the tower. The latter proves projection compatibility through the actual tower straight transitions.

The following are **source-inspected only** in this checkpoint:

- `HaveTapeTransfer.proved` in HaveTapeTransfer/ClosureTransfer aligns a phase stage, uses rank and row instances, and applies `Tape.Label.finalize_phase`.
- `modesTheory` in ModesClosure chooses a sky using the energy input, uses exact energy, heaviness and the resolver, and identifies the constructed sky's measures with `modeMeasure`. It supplies mass and reflection fields of IsSpectrum. This is the next manageable compiled target.
- `waveTheory` in WaveClosure supplies wave construction, cost and distribution extensionality.
- `HaveLevelWaveClosure` installs all four instances. `HaveWaveClosure` additionally requires the second-countability closure. `LevelClosureArtin` and `ArtinClosure` are the other inputs to calibrated regularization.

These declarations locate the production questions more precisely than the occurrence of a zero-count module in the full solution. In particular, the guide's historical finite-Galois zero-count input and the syntactic dependence of the compiled roots are different questions. We do not infer that the unbuilt closures are free of earlier analytic information.

## New checked consequences

| Declaration in CurvyAudit | Conclusion under displayed hypotheses |
| --- | --- |
| `rationalDatum_spec` | The constant trivial character has explicit data (all coefficients 1, conductor log 1 = 0, one zero gamma shift, no negative shifts), for any finite Galois field. This is direct local algebra. |
| `towerArtinTrace` | For any GField and character with MatchesFrob, the tower's test obtained by time and Artin-character pullback equals the arithmetic trace. |
| `towerArtinTrace_eq` | Two valid towers with the stated matching and comparison inputs agree on those pulled-back character tests. |
| `levelArtinPullback` | An actual field restriction transition preserves the time test multiplied by the pulled-back character. |
| `levelArtinFreq` | Character-compatible irreducibles across that transition have identical normalized frequency measures. |
| `levelArtinMass` | Those measures have equal singleton masses at every real frequency. |
| `towerRationalTrace` | The canonical rational datum, including **every** prime-power coefficient, gives the scalar trace. |
| `towerCanonicalCalibrated` | The actual regularization bump satisfies Reg.Calibrated under the three displayed tower interfaces. |
| `towerArtinTrace_from_transfer` | The trace conclusion holds when the two wave interfaces are supplied through the actual constructors from the transfer, ambient, modes, wave and countability inputs. |

These theorems are internal to the pinned upstream types. The general character theorem retains `MatchesFrob` at the chosen field and does not use the trivial-field matching proof for a nontrivial representation. Equality of the normalized frequency measures, hence of their restrictions to the same Borel height window and of their singleton masses, is a legitimate comparison on a compatible character pair. It is neither an isomorphism of entire eigenspaces nor a construction of continuity, integrality or positivity across unrelated systems. For example, pulling a C2 character back along S3 → C2 does not produce the standard rank-two character.

## Independent finite controls and orientation

The exact rational finite distributions in `tower_controls.py` exercise evaluation against time functions and both characters of C2 under the sign quotient S3 → C2. All 36 sign-quotient product laws check exactly. Pushforward and pullback traces agree for 486 tests. Reversal of time is rejected by 408, collapse to time zero by 476, and multiplying by the fiber size by 472. Distinct upstairs mass distributions at an identity and a three-cycle have exactly the same quotient distribution; their standard character values are 2 and −1. This demonstrates a concrete loss of twisted information under a coarser projection. It does not refute the upstream theorem for compatible characters.

An origin-offset test on 243 profiles reproduces the exact defect (5/7) times evaluation at zero. All exact controls agree under normal and optimized Python. They are finite algebraic controls, independent of Lean or any L-function zeros.

In the poles-minus-spectrum convention, the canonical rational datum has positive prime samples at both orientations, no conductor term, and both real-place half terms. In Curvy's zero-minus-poles convention these signs reverse. The first verified zeta window detects an origin offset only with its own corrections; later support windows cannot. The current comparison and PR #26's ramified identity establish a conditional internal upstream transport, not a Curvy-to-upstream cutoff map. In particular a standard-character trace with conductor 229 requires its own Artin matching, real shifts and analytic input, and cannot be substituted into the zeta bound.

## Reproduction and verification

Use the exact upstream Lean 4.34.1 compiler (commit `5045d0056413266e57c625dcd7c365b10e377c52`) and mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` with the eight dependency pins recorded in the receipt. The driver extends the verified #26 driver and leaves its strict source, manifest, warning, axiom and kernel replay checks unchanged. New modules are outside the Curvy Lake library.

```sh
cd Curvy
# Put upstream's pinned lean, lake and leanchecker on PATH.
MATH=/absolute/path/to/pinned/math
BUILD=/absolute/path/to/new-isolated-slice
python3 -B research/tensor-audit/tower_slice.py plan "$MATH" > /tmp/tower-plan.json
python3 -B -O research/tensor-audit/tower_slice.py plan "$MATH" > /tmp/tower-plan-opt.json
cmp /tmp/tower-plan.json /tmp/tower-plan-opt.json
python3 -B research/tensor-audit/tower_slice.py setup "$MATH" "$BUILD"
python3 -B research/tensor-audit/tower_slice.py audit "$MATH" "$BUILD" > /tmp/tower-receipt.json
cmp /tmp/tower-receipt.json research/tensor-audit/tower-receipt.json
python3 -B research/tensor-audit/tower_controls.py
python3 -B -O research/tensor-audit/tower_controls.py
```

The normal and optimized plans agree byte-for-byte. The combined plan covers 688 distinct upstream OAI sources and 318 distinct external imports. The initial isolated build reused the exact source artifacts from #26 and separately built Tower.Calibration (4,120 jobs), WaveTransition (4,182 jobs), and the group URep.CylChar, Global and Reg.Finish (4,192 jobs). These are build scheduler counts, not proof counts. To accommodate the workspace capacity, disposable generated IR output was relocated to a temporary filesystem within the isolated build; no upstream source, pin, proof check or prior receipt was altered. Reproduction on a larger filesystem needs no such relocation.

**Verified receipt.** [tower-receipt.json](tower-receipt.json) SHA-256 `98545e82f6d9a5bd852497b2ff6eb57e67e5f99331125a82f9f61a4a2ca3ccfe`. The combined 4,597-job build passed. All nine local theorems compile with warnings as errors and autoImplicit disabled. Seventeen axiom reports and seven private declaration walks passed with only propext, Classical.choice and Quot.sound. Eight targeted `leanchecker -v` replays passed (Tower.Calibration, WaveTransition, Global, Reg.Finish, LevelSpectrum, URep.CylChar and both local modules). No added axiom or sorryAx was accepted. The dependency graph sizes at time_calibration, IsLevel.spectrum, haveLevelWave_of and haveWave_of were 73,857, 54,158, 76,085 and 74,733 respectively; at levelArtinMass, towerArtinTrace_from_transfer and towerCanonicalCalibrated they were 68,067, 79,150 and 75,022. These are syntactic checked declaration references, including body, type and constructor edges, not claims of semantic minimality.

The 34 existing Curvy independent controls all passed and all rejected optimized execution, using the exact command loop in [the prior receipt notes](artin-comparison.md). Curvy's actual Lake library, scripts and pins are unchanged versus its verified #22 full gate. No fresh whole-Curvy gate or fresh Mathlib closure replay is claimed. The manuscript's proof and originality boundary remain unchanged; the follow-up is documented separately.

## Next dependency

Prioritize compiling ModesClosure and WaveClosure, then trace the transfer stage itself (including the rank and row prerequisites). The prior pinned header inventory gives the following closure sizes, not compiled proof counts: ModesClosure 205 OAI modules, WaveClosure 193, HaveTapeTransfer.ClosureTransfer 1,498, HaveLevelWaveClosure 1,921, HaveWaveClosure 8,623, LevelClosureArtin 7,232, ArtinClosure 953, HaveRegClosure 10,078. Full closure verification requires substantially more storage and time than this slice. The two complete RH root replays and their Comparators remain outstanding. The all-prime arithmetic bridge, Curvy-independent global space and comparison morphism, and justified transfer of finite cutoffs remain open.
