# What the trivial mode counts

1 January 2027 · Follow-up to [the common phase](aligned-inputs.md) at
[Curvy 5155e1c](https://github.com/LadyElinor/Curvy/commit/5155e1c6d6546e35bbc4a46b07f9e4dce5df6df6).
The [upstream source](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/NumberTheory/Langlands)
was also the tip of main at the check.

## Statement and boundary

Fix the ambient arithmetic, label and compatible phase of #33. Let $M$ be
the mode measure of the trivial representation for the phase's prime law,
with the **complement** of the retained primes omitted.
[PhaseZetaMass.lean](PhaseZetaMass.lean) compares its atoms with
$n(x)$, the natural analytic order of the Riemann zeta function at
$1/2+ix$. For every real $x$ and any finite set $A$ of real ordinates,

$$
 M(\{x\})=2\pi n(x),\qquad
 -\sum_{x\in A}\frac{M(\{x\})}{2\pi}w(x)
 =-\sum_{x\in A} n(x)w(x).
$$

The weights may be complex. No simple-zero hypothesis is used. The
conversion from meromorphic to analytic order uses analyticity away
from 1 and excludes infinite order via the finite integer provided by
the upstream lemma. This result is conditional on the phase even at
the trivial representation. No new phase is constructed here.

## How the exact integer enters

Relative to the linked upstream directory, the proof passes through
`ArithmeticIntersections/IsSpectrum/ZetaMass.lean` and `ModeEuler.lean`.

1. At the trivial representation, probability of each local law fixes
   its character integral to one. The comparison uses the primitive
   character modulo one, with no extra exceptional set. The general
   `mode_euler` uses first coefficients outside summable exceptions,
   temperedness and explicit uniqueness to identify the wave with an
   Euler trace on all smooth compactly supported tests.
2. The Dirichlet implementation supplies analytic continuation and the
   functional equation. In `mode_mass_order`, the spectral weight is
   minus the mass of the normalized measure `modeZ`. The frequency bound
   provides weighted summability. `ExplicitResidue.lean` compares residues
   with an Abel limit of translated tests. At $ix$ neither polar term at
   $\pm1/2$ contributes. The two negative signs cancel.
3. The trivial representation has dimension one, so `modeZ` scales
   $M$ by $1/(2\pi)$. The gamma factor contributes order zero on this
   line. The result is stronger than the abstract mass inequalities
   because it uses an analytic comparison.

The derivation does not take an enumerated list of zeros as a parameter.
That observation alone says nothing about the independence of the
phase construction. In the [Family 389 manuscripts](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026),
Paper I (lines 7673–76) invokes a Dedekind critical-line result in the
discriminant estimate. Paper II (107–117, 489–494) separates the
height pairing from the eigenspace count and cites earlier Dedekind
and Artin inputs. Paper IV (211–221) attributes local markings to III.
These are source observations. A named dependency scan cannot rule
out equivalent statements expressed through other definitions.

## Finite windows

Both angular transforms use the positive exponential. For a line zero,
Curvy's argument $(z-1/2)/i$ equals $x$. Upstream `ModeWave.lean`
subtracts the frequency integral from poles. Reverse the sign of the
atomic term before using Curvy's zero sum. The two oriented prime
terms in Paper IV (2533–43) then have the negative prime sign used
by [Curvy](../../Curvy/GuinandWeilWindows.lean).

Write $A_R$ for the positive-sign weighted line sum, $B_R$ for the
remaining terms of Curvy's open-strip sum with $|\Im z|\le R$, and
$C$ for Curvy's real-place and pole corrections together. In the
notation of Curvy's four windows for real even smooth compactly
supported $g$ and $R\ge1$, the triangle inequality gives

$$
 |A_R-C-c|\le E_R(g)+|B_R|.
$$

Here $c$ in window order is $0$, $-\sqrt2\log(2)g(\log 2)$,
$-\log(2)g(\log 4)$ or $0$. This is a written comparison after
partitioning the finite sum. The new Lean theorem handles the line
terms only. It gives no estimate on $B_R$ and no identification of a
harmonic eigenspace. The two toolchains remain separate.

The synthetic control enumerates five multiplicities from zero to
three at each of three inclusive radii, using quarter-turn Fourier
weights. Asymmetric fixtures detect reflection. A formal off-line
pair shows why line projection alone loses data on unrestricted lists.
These are tests of accounting conventions, with no computed zeta zeros.

## Next dependency

Audit the specific production of a full witness at bandwidth $1/50$.
`PrimeMotion/IsLevel.lean` already includes one in `hasWitness`.
Invoking `IsLevel.exists_witness` would unpack that field. For the
discriminant-229 example, the trivial character computation cannot
replace construction of a nontrivial coefficient comparison at the
retained primes or the separate inertia and completion checks.

## Reproduction

Use the same isolated upstream Lake project and built roots as #33,
including autoImplicit false and warningAsError true in its lakefile.
Run from the parent of Curvy, math, upstream-build and lean434. The
pins below check the nine packages used in this slice against the
full upstream manifest. The project imports neither Curvy nor the
other upstream libraries. No upstream file is edited.

```bash
set -e
export PATH="$PWD/lean434/bin:$PATH" LEAN_NUM_THREADS=2
A=$PWD/Curvy/research/tensor-audit
N=OAI.NumberTheory.Langlands.ArithmeticIntersections
cd upstream-build
python - <<'PY'
import json, subprocess
from pathlib import Path
full={x['name']:x['rev'] for x in json.load(open('../math/lean/lake-manifest.json'))['packages'] if 'rev' in x}
subset=json.load(open('lake-manifest.json'))['packages']
if len(subset)!=9: raise ValueError('wrong dependency count')
for p in subset:
    name=p['name']
    rev=subprocess.check_output(['git','rev-parse','HEAD'],cwd=Path('.lake/packages')/name,text=True).strip()
    if rev!=full[name] or rev!=p['rev']: raise ValueError(name)
    print(name, rev)
PY
for opt in '' -O; do
  python $opt "$A/zeta_mass_plan.py" ../math > "../zm$opt.json"
  python $opt "$A/zeta_mass_controls.py"
done
cmp ../zm.json ../zm-O.json
sha256sum ../zm.json
lake build +$N.IsSpectrum.ZetaMass:olean
lake env lean -DautoImplicit=false -DwarningAsError=true -R "$A" -o .lake/build/lib/lean/PhaseSpectrum.olean "$A/PhaseSpectrum.lean"
lake env lean -DautoImplicit=false -DwarningAsError=true -R "$A" -o .lake/build/lib/lean/PhaseZetaMass.olean "$A/PhaseZetaMass.lean"
B=OAI.NumberTheory.Langlands
CURVY_EXACT_REPLAY="$N.IsSpectrum.ModeEuler $B.ExplicitResidue $B.Dirichlet.Dirichlet $N.IsSpectrum.ZetaMass PhaseSpectrum PhaseZetaMass" lake env lean -DwarningAsError=true "$A/ReplayExact.lean"
lake env lean -DwarningAsError=true --run "$A/Paths.lean" PhaseZetaMass $N.phaseZetaFinite $N.phaseZetaAtom $N.curvyPhaseSpectrum $N.IsSpectrum.zeta_mass $N.IsSpectrum.mode_mass_order $N.IsSpectrum.mode_euler $B.Explicit.uniqueness $B.EulerData.residueTheory $B.Dirichlet.continuation $B.Dirichlet.fe $N.modesTheory $N.HaveTapeTransfer.proved RiemannHypothesis > ../zeta-graph.log
cat ../zeta-graph.log
test "$(grep '^unreached ' ../zeta-graph.log)" = 'unreached RiemannHypothesis'
test "$(wc -l < ../zeta-graph.log)" -eq 13
```

Check the two local axiom reports against the [receipt](zeta-mass-receipt.json).
The graph walker rejects unexpected axioms. The negative query checks
one precise declaration name. Exact module replay starts from compiled
imports and does not recursively replay every imported declaration.

The graph reaches the eleven requested positive targets among 107,263
declarations, including explicit uniqueness, residue theory, Dirichlet
continuation and the functional equation. It did not reach Mathlib's
declaration named RiemannHypothesis. This says nothing about the
existence of the input phase. All six selected replays passed.

The Curvy command `python scripts/verify.py` passed 34 controls with
optimization refusals and stopped at lake build because the separate
4.36.0 toolchain was unavailable. This research slice stays outside
Curvy's library. The clean integration gate remains outstanding.
