# Field refinement in the static limit

2 January 2027 · [Curvy #36](https://github.com/LadyElinor/Curvy/commit/5dfefb926a385d32e24c71a69c82381798eb3eba) · [upstream arithmetic intersections](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/NumberTheory/Langlands/ArithmeticIntersections)

## What passes to the limit

In [the emitter audit](emitter-closing.md), the field restriction law
came from `Node.Holds.refine`. Here we trace that law through assembly
and isolate a weaker sufficient condition for the field equation alone.
The [Lean file](FieldTransfer.lean) separates two questions.

1. When do the two slots of a fixed field inclusion agree in a canonical
   limit? Under separate rank and strip bounds for the two fields, the
   exact criterion is vanishing rank distance for each fixed profile.
2. How does the actual upstream proof obtain a valid spindle on all
   fields? It assumes rooted systems on the tower stages with exact
   refinement, then combines finite averages, passage to the limit and
   compatible transitions between widths. The new criterion does not
   replace the other laws of that construction.

### Rank distance detects compatibility

Take a passage `p`, a fixed width and multiplier, and hubs $x_i$ indexed
by its frame. Each hub assigns a subobject, called a slot, to a field and
a profile. For an inclusion $F\le G$ write $j^*f$ for pullback from the
smaller Galois group by restriction. Put

$$
X_i=x_i(G,j^*f),\qquad Y_i=x_i(F,f),\qquad
\Delta_i=\operatorname{rk}(X_i)+\operatorname{rk}(Y_i)
           -2\operatorname{rk}(X_i\cap Y_i).
$$

Assume that for each of these fields the slots eventually satisfy
`Price.IsSlots` and `Price.Cheap` at the same fixed multiplier and width.
The first includes neutrality, ambient rank, the slot rank formula and
preservation of joins. The second is a degree bound on single-color strips.
For the canonical limit $x$ defined by `Hub.lim`, `curvyApproxRefines` gives

$$
\bigl(\forall f,\ x(G,j^*f)=x(F,f)\bigr)
\quad\Longleftrightarrow\quad
\bigl(\forall f,\ \Delta_i(f)\longrightarrow 0\ \text{along the frame filter}\bigr).
$$

The quantifier over profiles sits outside the limit. No bound uniform
over moving profiles is asserted. The filter need not be ordinary
sequential convergence. For this criterion the two fields can be
analyzed without a target palette or a comparison of local windows.

The distinction between a total definition and a witnessed limit is
essential. `Arith/Passage/Total.lean` gives default values outside its
existence conditions. Equality of default values would provide no useful
evidence. In our proof, neutrality and the rank bound give `UI` by
`UI.of_neutral`. The theorem `tight_slot` in `Mixed/TransferTight.lean`
approximates each fixed profile by a step profile and bounds the cost of
that approximation. This gives tightness for each slot. Now
`Bridge.exists_Cut_of_tight` and `Passage.totalCut_spec` exhibit the
actual limiting cuts. In `Arith/Cut.lean`, `Bridge.Cut.tendsto_dist`
passes their rank distance to the limit. Separation of the metric and
uniqueness of the limit give both directions of `curvySlotIff`.
This specializes the upstream metric theory to the field equation.
We claim no priority for the underlying distance result.

### Where the exact law comes from

`curvyPairRefines` adds eventual validity of the source hubs and eventual
membership for each of the two fields. The intersection of these three
filter events gives equality by `Node.Holds.refine`, hence zero distance
there. No single stage supporting every field is required. Merely having
each field occur infinitely often would be insufficient. Even and odd
stages can support different fields with no common stage.

`curvyHub` uses the complete upstream `Finish.hubTransferAPI` to pass
all working-hub laws. This requires `Palettes.Reaches`, which includes
specialization data and bridges at places. `Mixed/TransferHub.lean`
uses the window and limit-specialization machinery for local lengths
and inclusions. In `Mixed/TransferLane.lean`, the refinement clause of
`Lane.works` only needs equality transport for the two slot families
once the relevant cuts and eventual agreement are supplied.

`curvyStatic` instantiates all five interface arguments of
`Mixed/Static.lean` using the checked upstream constructions of
`HaveCanSpec`, `Avg.HubAPI`, `Agg.API`, `HubTransferAPI` and
`Base.HaveHome`. The conclusion is existence of a spindle valid on
all fields with multiplier one. It is conditional on a valid, regular
base with `Full B.R`, a place tower, and for
every tower index $k$ and natural number $n$ a rooted hub at width $n+1$ for the fields under $T.K(k)$. A rooted hub must
satisfy the laws itself and at each prescribed child. These are strong
arithmetic inputs.

There is a small reduction in the hypotheses. Upstream
`staticAssembly` asks separately for neutral objects of every positive
real rank. In `curvyNeutrals`, fix just one tower level. For a target
rank $a>0$, choose an integer $n>a$ and the root of width $W=n+1$.
Use an index supported at a single prime with value $W-a$. Its degree
is $W-a$, so this is a legal transition to width $a$. Rootedness gives
a working child. At multiplier one the child's bundle is neutral of
rank $a$. We use this result at level zero in `curvyStatic`. The
upstream proof in `Mixed/Load.lean` instead requests a foundation
directly at the desired real width via the offer. Our argument only
uses the integer-width root family already required by static assembly.

* Tower cofinality and `ScalarAssembly.cofinal'` give eventual coverage
  for each fixed field. `ScalarAssembly.splice_valid` uses working
  children and the index and transition laws.
* `Agg.CanAssemble.hub` first takes finite averages, then applies
  `HubTransfer.lim`. In `Agg.CanAssemble.steps` a separate argument
  transports maps and slot images using the high-density step relation.
* `Agg.CanAssemble.spindle` combines these facts. The separate theorem
  `Finish.spindleTransferAPI` concerns persistence of an already given
  family of spindles. Static assembly constructs its spindle from hubs.

## Independent tests and scope

[Set controls](transfer_controls.py) use the sign quotient of $S_3$
from the discriminant-229 example. They model coordinate subspaces
with rank given by the fraction of coordinates. With six coordinates
and all 720 permutations of the labels, the two sign classes always
have the correct sizes. For a fixed sign class, the counts of
permutations displacing zero, one, two or three members are respectively
36, 324, 324 and 36. Thus the marginal ranks alone do not certify
refinement.

In $n$ copies, exchange two opposite signs in only the first copy.
The two nontrivial pullbacks have rank distance $2/(6n)=1/(3n)$ from
the originals. Make the same exchange in every copy and the distance
stays $1/3$. Both preserve all four subset sizes. The script checks
these formulas for $1\le n\le128$, quantifier controls including a
moving exceptional profile, and 4,096 rational width inputs. These
models do not satisfy a verified arithmetic passage. In particular,
they supply no independent construction of the input hubs.

In the [Family 389 sources](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026),
Paper I lines 2663–68 define rank distance and lines 10203–20 and
11726–45 discuss simultaneous restrictions. This audit stops at
static validity. Paper III lines 495–505 use a cofinal tower of marked
Lie levels. Identifying that tower with this construction would need
additional maps and motion data.

The finite sign test does not give the rule at 229. Paper II lines
22922–31 describe the inertia average taken separately at each return.
Paper IV lines 2522–44 put the conductor contribution at the origin
with positive sign and the prime sum with negative sign, with conjugate
coefficient at negative time. Field compatibility does not compute
the invariant local factor or conductor. There is no transfer of Curvy's
spectral windows here. The earlier zero counts described in the guide
at lines 464–74 are separate from the slot equation. No new zero,
positivity or originality claim or change to the Guinand–Weil manuscript,
concordance or PDF follows.

## Reproduction

Use the [isolated setup](emitter-closing.md#reproduction-and-boundary)
at Lean 4.34.1 and the pinned upstream revision. From the parent of
Curvy, math, lean434 and upstream-build run

```bash
bash Curvy/research/tensor-audit/verify_transfer.sh
```

The [receipt](transfer-receipt.json) contains the source plan digest,
compiler and package revisions, axiom reports, replay list, dependency
paths and controls. The end-to-end script reproduced the component runs, including all four
path logs, the axiom reports and the replay list. The pinned
plan covers 870 upstream source blobs and 244 external import names.
Six local declarations use only the three standard axioms. Sixteen
named modules passed kernel replay from compiled imports, including
the local module. This does not recursively replay all imports.

| Compiled root | Declarations visited | Distinguishing path |
| --- | ---: | --- |
| `curvyApproxRefines` | 50,171 | Tightness and distance passage, without the node refinement projection |
| `curvyPairRefines` | 52,409 | The metric criterion and the node projection |
| `curvyHub` | 53,995 | `hub_transfer` → `Lane.works` → the node projection |
| `curvyStatic` | 68,425 | Assembly via `Agg.CanAssemble.hub` and `HubTransfer.lim` |

These are overlapping reference searches including types, bodies and
constructors. The shortest recorded path to the node projection from
the static root goes through averaging. We therefore queried the
working-hub root separately to check the route through limit transfer.
Negative results apply only to the named queries.

The 34 Curvy controls and their optimization refusals were rerun.
The [clean Curvy 4.36.0 gate](emitter-receipt.json) is the confirmed
result from #36 for the identical library, scripts and pins. This
external audit is isolated from the Curvy build.

## Next dependency

Source inspection of `Mixed/Offer.lean` and `Mixed/Load.lean` points to
`offer_foundation` and the conversion of foundations to rooted hubs.
Check how synchronization and resonance supply the child laws.
The separate header survey counts 378 upstream modules for `Mixed.Load`,
including 152 outside this build. The full `First.FirstClosureOfferAPI`
import closure has 5,848. Those larger constructions remain unaudited
by this replay. Neither the static conclusion nor the metric criterion
constructs an independent harmonic space.
