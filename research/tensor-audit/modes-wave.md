# Actual modes and wave constructors; a ramified fixed-law obstruction

1 January 2027. Follow-up to [tower calibration](tower-calibration.md).
Upstream source: [openai/math at a2bbc6fd79ca59f967fa6599169d1e688ca75185](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185).
Curvy base: draft #27, `022400812f7c7f44ffc8f27cd07b8d926d199ea5`.
Use the same separate pinned upstream compiler and dependencies as the earlier
slices; no upstream source or Curvy mathematical-library pins are changed.

## What the actual closure supplies

The previous tower audit had three upstream propositional interfaces for
wave production: `HaveTapeTransfer`, `Arith.HaveTiltTrick`, and modes/wave
theory (plus `HaveSC` for the full tower). This checkpoint builds the actual
`ArithmeticIntersections.ModesClosure` and `WaveClosure` proof terms.

Read `IsSpectralEnergy/Input.lean`, `SpectraMixed.lean`, `SpectraDefs.lean`,
`ModesClosure.lean`, `SignedClosure.lean`, `ScalarSupport.lean`,
`ThetaClosure.lean`, `SpecSky/Selectors.lean`, `SpecSky/SkyMass.lean`,
`SpecSky/SkyFinish.lean`, `PairUnique.lean` and `Wave/WaveExists.lean`
under `lean/OAI/NumberTheory/Langlands/ArithmeticIntersections/`.

* `IsSpectralEnergy E S h` is a global hypothesis. It extends `IsEnergy E`,
  requires sparsity and probability laws, a mixed inequality on disjoint
  nonnegative signals, and a cap on the energy of the interval-exponential
  profiles for every positive interval length. The raw cross term has the
  pole product **minus** the retained prime sum and its reversed orientation.
  It is not the assertion that separate prime circles have the right labels.
* `modesTheory` installs the actual `signedTheory`, obtains a sky from
  `he.sky`, uses positive selectors for exact energy, and obtains the heavy
  mass bounds using second/fourth rank-one projector tests. The selectors
  employ a positive cushion in the zero-frequency gap. Sky finish supplies
  centrality, atomic-residual pairs and the residual law; the resolvent supplies
  nonzero measures. The pair's uniqueness identifies the chosen
  `modeMeasure` with the pure-point sky measure. This is a proof of an
  implication from the energy hypotheses, not a construction of the energy
  from the cubic field.
* The scalar route uses actual `PackedRep.scalar`: restrict a represented
  measure to the zero set of the Fourier transform of a theta test. The
  `thetaB_zero_iff` proof uses the classical completed zeta function,
  an entire Laplace transform identity, and the nonvanishing gamma factor on
  the critical line. Thus the scalar spectral support consists of zeros at
  1/2 + it. This direction neither enumerates all zeros nor proves every zero
  lies on the critical line. The historical guide's use of earlier Dedekind
  RH/Artin holomorphy in the finite Galois count is a separate source fact.
  The presence of the zeta function or a module import does not establish
  dependence on any earlier RH proof.
* `waveTheory` uses `Wave.construction`, `Wave.dist_ext` and `Wave.cost`.
  The construction starts **from** `IsSpectrum`: full law, gap sequence,
  finite gauge, bounded contact moments, prime and beta slices, and an
  ultrafilter maker. It exhibits a wave satisfying the required test
  identities and supplies the witness for the chosen wave. It does not
  independently produce the initial spectral data without that hypothesis.
* The new `closedLevelWave` and `closedWave` use the concrete constructor
  instances, leaving `HaveTapeTransfer`, `Arith.HaveTiltTrick`, and (for the
  latter) `HaveSC` visible. These are real next targets: compiling a
  conditional theorem is not replaying the proofs of those instances.

The atomic part is normalized by dim/(2 pi). The upstream lower bound is
one per supported point, strengthened to two at zero for real type. Neither
bound implies integral multiplicities. `ModesWaveBridge.lean` proves the
strengthened normalized bound from the actual modes theorem and separately
the support-to-zero direction. It also proves conditional uniqueness of two
admissible energies on nonnegative signals, using their atomic measures.
There is no finite-height spectral identification with Curvy.

## A precise information boundary, relevant to 229

Let S be the omitted set. The raw time kernel ignores every coefficient at
a prime in S. `kernel_omitted`, `pair_omitted` and `chosen_pair_omitted`
prove this for arbitrary coefficients and all smooth compact tests: every
predicate defining the chosen pair is identical. Equality of epsilon-chosen
objects alone does not establish existence of such a pair.

For probability labels h and h' agreeing off S, `modes_omitted` proves
equality of the atomic measures and residual densities. `energy_omitted`
shows the entire IsSpectralEnergy premise is preserved if the omitted laws
are replaced by other probabilities (the raw mixed cross term is identical).
`energy_unique_on_signals` then compares any two admissible energies with
these retained laws, using the actual `modesTheory`. This is an
information-loss result for arbitrary omitted labels, not a claim that the
residual cannot reconstruct a canonical **correct** ramified coefficient
after other assumptions.

In fact, there is a direct obstruction to treating the ramified local factor
as an ordinary fixed probability law on S3, even if the omitted set is
removed. The raw normalized trace coefficient at the j-th return is

    E_h[chi(g^j)] / dim(chi).

At residue degree one, the Artin coefficient instead averages
chi(sigma Frob^j) over inertia sigma, not chi((sigma Frob)^j).
For the rank-two standard character and transposition inertia, these
unnormalized values are 1 at every repetition. This is the fixed-line factor
(1 - 229^(-s))^(-1) in Curvy, and the normalized coefficient is 1/2.
An ordinary probability distribution on S3 has normalized sixth return
1 for every nonzero-dimensional character, since g^6 = 1 for every g.
Even the tempting uniform law on {1,tau} fails at the second return.

`RamifiedPowerBridge.lean` formalizes the sixth power via the finite group
cardinality theorem, the corresponding normalized coefficient for any
probability law, and the incompatibility with the actual Artin coefficient
under explicit S3 Galois, inertia, residue degree and character hypotheses.
The latter are the arithmetic interface checked separately in Curvy; the
proof does not identify the upstream abstract field with Curvy's splitting
field. In the presence of the actual conditional Artin comparison,
`ramified_must_be_omitted` proves that such a prime belongs to S: otherwise
`HasFullLaw.fullCoeff_of_notMem` would identify the actual unnormalized
sixth return 1 with 2. This is not a contradiction in the upstream approach.
The full law is a **time-indexed** kernel; its prime coefficient is
dim * charMoment(w(primeTime(p,j)),rho), not necessarily the moment of
a fixed label raised to a power at omitted primes. This is exactly a reason
to distinguish the raw retained data and the recovered full law.

For 229 the conditional arithmetic inputs coincide with the earlier
[rank-two control](artin-comparison.md). The conductor contribution log 229
and real shifts (0,0) remain as in #26. This establishes no new all-prime
class-field reciprocity theorem and does not transport Curvy's finite
windows to an upstream finite spectral cutoff.

## Independent adversarial controls

`modes_controls.py` uses rational coefficients in separate formal
primeWeight(p,j) units. The tests check both orientations at each return;
the correct unnormalized pair at 229 has signed coefficient -2 for an
even test equal to one at both samples (normalized -1). Changing laws
at 229 is invisible when omitted, but restored samples detect mutants;
changing a retained label is visible. It compares the genuine inertia
average (including the Frobenius lift) with the incorrect average of powers.
It also uses a four-point cyclic Fourier calculation to test positive
selectors: adding a positive constant costs exactly the scalar zero mass,
and a nonzero cushion mass breaks the isolated selector equation.
Real tests alone cannot distinguish unequal splits between a conjugate
pair of weights of equal total mass; reflection is additional structure.
Fractional weights 3/2 and 5/2 disprove inference of integrality from lower
bounds 1 and 2 in isolation. These finite algebra controls are not models
satisfying the upstream global energy axioms.

## Reproduction and verification boundary

The prior #27 receipt is unchanged (SHA-256
`98545e82f6d9a5bd852497b2ff6eb57e67e5f99331125a82f9f61a4a2ca3ccfe`).
The upstream remote HEAD was still the pinned revision on this run. The
separate build uses Lean 4.34.1 compiler commit
`5045d0056413266e57c625dcd7c365b10e377c52`, Mathlib
`d13f23b723b8a846827a245b89c10fc7d3f11612` and the eight other pinned
dependencies recorded in the receipts. The upstream manifest hash is
`b0848e3682e0e50761a717d4ea92a40321db8d695a22d3790b3e8b8b13814168`.

From the Curvy root, with the exact upstream compiler's bin directory on PATH
and the separate upstream checkout MATH and prepared isolated build BUILD:

```sh
python3 -B research/tensor-audit/modes_slice.py plan "$MATH" > modes-plan.json
python3 -B -O research/tensor-audit/modes_slice.py plan "$MATH" > modes-plan-opt.json
cmp modes-plan.json modes-plan-opt.json
python3 -B research/tensor-audit/modes_slice.py audit "$MATH" "$BUILD" > modes-receipt.json
python3 -B research/tensor-audit/ramified_slice.py plan "$MATH" > ramified-plan.json
python3 -B -O research/tensor-audit/ramified_slice.py plan "$MATH" > ramified-plan-opt.json
cmp ramified-plan.json ramified-plan-opt.json
cmp modes-plan.json ramified-plan.json
python3 -B research/tensor-audit/ramified_slice.py audit "$MATH" "$BUILD" > ramified-power-receipt.json
python3 -B research/tensor-audit/modes_controls.py > modes-controls.log
python3 -B -O research/tensor-audit/modes_controls.py > modes-controls-opt.log
cmp modes-controls.log modes-controls-opt.log
```

For a new isolated build use the driver's `setup "$MATH" "$BUILD"` first.
The successful build here used the existing pinned source/cache from #27,
adding only missing dependencies; the two closure targets built in 3,704
jobs, the union of all selected roots in 4,815 jobs. The audit checks SHA
identities of 808 upstream source blobs, 346 external import names, exact
package revisions, ordinary compilations with local
`-DautoImplicit=false -DwarningAsError=true`, and kernel replay of selected
modules. Upstream builds use the audit driver's pinned warnings-as-errors
configuration, not Curvy's toolchain.

The [modes receipt](modes-receipt.json) records 24 axiom reports (13 upstream
and 11 local), ten targeted kernel replays and seven body/type/constructor
reference-graph queries. The shortest body-started paths show the actual
modes theorem reaches sky, selectors, heaviness, pair identification and
resolver; the actual signed theorem reaches PackedRep.scalar and
thetaB_zero_iff; the actual closed-wave corollary reaches the transfer
**interface** result. The walker is not itself kernel replay. The [ramified receipt](ramified-power-receipt.json) separately recompiles the
four local modules, checks the four new theorems, replays all four modules,
and shows the actual body path from ramified_must_be_omitted through
recovered_ramified_standard to compare_artin, as well as the raw full-law
identity. Every axiom report contains precisely propext, Classical.choice
and Quot.sound, no sorryAx or added axioms.

Receipt SHA-256:

- modes-receipt.json: `a7d4c21fb8dfba9dc86bbb72257df8e23f7916a413f377767b0201e0d69802d4`
- ramified-power-receipt.json: `9b407130665847e8c2e3f69b855a696cb877a1ea94db1a776e26c88509f18538`

The local finite controls passed with byte-identical normal and optimized
output:

```
PASS 432 omitted return probes; 84 restored mutations, 240 lost-orientation mutations; 64 selector laws, 48 nonzero-cushion controls; 24 inertia averages, sixth-power obstruction; 81 real probes, reflected split and fractional-mass mutants
```

All 34 existing Curvy independent controls passed normally; each refused
optimized Python as designed. No Curvy library module, verification script,
toolchain/dependency lock, manuscript theorem, claim concordance or PDF is
changed. This is an outside-library research checkpoint, not a new Curvy
integration candidate; the full clean Curvy build gate was not rerun.
No claim of external origin priority, RH, GRH, positivity or global comparison
is made.

Next: reify the inputs through the actual arithmetic tilt and height transfer
proofs (rank/row/phase interfaces), countability closure and full analytic
Artin closure. Check actual RH and Hecke RH roots independently only once
their required declarations are available. Compare the time-indexed
ramified law, rather than a fixed label, to Curvy's inertia-fixed trace;
preserve the separate all-prime and independent-space existence questions.
