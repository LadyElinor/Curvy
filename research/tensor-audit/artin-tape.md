# Where the full Artin tape comes from

2 January 2027 · Based on [Curvy #34](https://github.com/LadyElinor/Curvy/commit/febc0883b923d597b5ccdecfa24631d54a0fb934)
and the [upstream Langlands source](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/NumberTheory/Langlands).
Upstream main still pointed at that commit on inspection.

The existence of a full tape matters because a level already contains
one. Extracting it from a level would leave the key existence question
unchanged. We traced the opposite direction, starting from the auxiliary
arithmetic data used to build the tape. The formal result is conditional.

## How the construction works

The [Family 389 source](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026)
in Paper I, lines 11735–45, describes simultaneous markings for finite
Galois extensions on one family, compatible under field restriction.
The following is a check of part of that assertion. Paper II's separate
zero count, the stabilizers in III and the completed trace in IV require
additional arguments. The guide's discussion of omitted ramified factors
at lines 467–74 is relevant to the comparison at 229.

A dual spindle packages an auxiliary arithmetic base, a reversal to
the original base and a family of slots on the auxiliary side. The
source calls that side the emitter. Given the spindle, Mixed/DualTape.lean
defines one emitter tape of bandwidth 0.54 and a color for each finite
Galois field. The reversed tape depends on the spindle alone. Its label
for a set of group elements is obtained by taking the complementary
color cell and then its annihilator under reversal.

[ArtinTape.lean](ArtinTape.lean) separates five statements.

* **curvyArtinTape** starts with a good dual spindle, a valid emitter tape,
  a valid color and the clustering condition for one field. Reversal gives
  a full tape, pricing and validity. The local label follows from the
  cluster at the unramified prime and the matching of sectors under
  reversal. This step uses no assumed level or Frobenius horizon.
* **curvyArtinFamily** uses the stronger closing conditions for the same
  spindle and the Frobenius horizon interface. For every positive bandwidth
  at most 0.54, the same narrowed tape is full and carries phases for
  every field. The quotient degree on a restricted box equals the old
  degree on its relaxed box, for every width and test in the statement.
* **curvyArtinLevels** specializes this result at 1/50 to obtain a level.
* **curvyArtinCells** checks that pulling a set back along field restriction
  commutes with reversal and bandwidth restriction. This uses the emitter
  refinement clause and the commutation of preimage with complement.
* **curvyArtinLocal** checks the smaller label against the larger
  Frobenius function followed by restriction at each prime retained by
  the smaller field. The larger function is defined at all primes.
  The conclusion does not assert the larger field retains that prime.

### Fullness and the role of the horizon

In ArithmeticIntersections/ETape/Valid/ReverseValid.lean, Valid.rev_full
fixes a box. Eventually the width exceeds its mass and is nonnegative.
The evaluation is then epic. The kernel degree equals the total degree
minus the box degree. Neutrality makes the total degree zero, so the
box degree plus kernel degree is eventually zero. This is the limiting
condition in fullness. Pricing comes separately from the complementary
cut degree in ETape/Color/Valid/ReverseLabel.lean.

Tape/Label/ArtinPhase.lean converts the price bound into separation.
The Frobenius horizon enters via ArtinLaw.lean. HaveHorizonFrob includes
finiteness of ramification and horizon laws both with and without deleting
ramified primes. Its proposed implementation in HaveHorizonFrob.lean
invokes Chebotarev. That implementation was inspected as source only.
The local theorem avoids this global input.

## Arithmetic control

[The finite control](artin_tape_controls.py) tests all four subsets of
the two-element quotient of the symmetric group on three letters. It
detects dropping the complement. Every pulled-back subset is invariant
under inversion, even though a three-cycle and its inverse differ.
Consequently a quotient check alone cannot certify orientation.

For the discriminant-229 cubic we compared permutation parity from root
counts with the quadratic character at 668 unramified primes through
5000. The repeated root singles out 229. For the splitting field and
its quadratic subfield this is a ramified rational prime. BaseArtin.lean
retains the complement of the ramified set. The separate inertia-invariant
factor from Curvy therefore remains necessary. No all-prime class
reciprocity, harmonic multiplicities or cutoff comparison is proved here.

## What still supplies the data

The following path is source inspection beyond the targeted replay.
FundamentalCurve/LevelClosureArtin.lean installs Mixed.Finish.haveArtinLabel.
Mixed/Finish/Artin.lean combines spindle existence, base duality and
the dual spindle laws. Mixed/Offer.lean obtains the spindle through
staticAssembly from an offer plan, neutral data and rooted foundations.
Mixed/Finish/FeedClosure.lean supplies a package of dependencies including
resonance, width and limit specialization. The assertion that a valid
spindle closes is used by Mixed/Finish/Dual.lean. We did not verify the
whole package or supply a concrete valid base for discriminant 229.

The next dependency is to check the source of emitter validity, valid
colors and clustering from spindle validity, beginning with the closing
lemma used in Mixed/Finish/Dual.lean. The local witness would then need
fewer inputs. This remains distinct from deriving the horizon.

## Reproduction and verification boundary

Use the isolated Lean 4.34.1 Lake project from [the preceding
audit](phase-zeta-mass.md#reproduction) with upstream-build/OAI
linked to math/lean/OAI. The Lake package sets autoImplicit to false
and warningAsError to true. From the parent of Curvy, lean434, math
and upstream-build run

```bash
bash Curvy/research/tensor-audit/verify_artin_tape.sh
```

The [receipt](artin-tape-receipt.json) records the component runs.
The source plan includes LevelClosureArtin and therefore covers 7,232
upstream files. Only 597 upstream modules are in the transitive import
set of the five new declarations. Nine named modules passed kernel
replay against compiled imports. The 74,057 declarations visited for
the level and 76,628 for the local comparison count references through
bodies, types and constructors. The counts overlap and do not measure
replayed proofs. Negative results concern only the named declarations
in those two searches.

Curvy's separate 34 Python controls and their optimization refusal
checks passed. The clean integration gate remains pending at Lake
because this workspace lacks Curvy's Lean 4.36.0. The audit changes
neither the Curvy library nor the manuscript's mathematical claims.
