#!/usr/bin/env bash
# Run from the parent of Curvy, math, upstream-build and lean434.
set -euo pipefail
export PATH="$PWD/lean434/bin:$PATH" LEAN_NUM_THREADS=4 A=$PWD/Curvy/research/tensor-audit N=OAI.NumberTheory.Langlands.ArithmeticIntersections
M=$N.Mixed
export PYTHONPATH="$A"
python - <<'PY'
from pathlib import Path
import json, slice as a
b=Path('upstream-build')
if not (b/'OAI').samefile('math/lean/OAI') or (b/'lakefile.lean').read_text()!=a.CONFIG:
    raise ValueError('wrong isolated build')
if (b/'lean-toolchain').read_text().strip()!='leanprover/lean4:v4.34.1':
    raise ValueError('wrong toolchain')
pins=json.load(open(a.HERE/'artin-tape-receipt.json'))['dependencies']
packages=json.load(open(b/'lake-manifest.json'))['packages']
full=json.load(open('math/lean/lake-manifest.json'))['packages']
if {p['name']:p['rev'] for p in packages}!=pins or any(p not in full for p in packages):
    raise ValueError('incorrect package pins')
for p in packages:
    root=b/'.lake/packages'/p['name']
    if a.run('git','rev-parse','HEAD',cwd=root).strip()!=p['rev'] or a.run(
            'git','status','--porcelain','--untracked-files=no',cwd=root):
        raise ValueError(p['name'])
PY
for opt in '' -O; do
    python $opt "$A/emitter_controls.py" > "emitter-test$opt.txt"
    python $opt - <<'PY' > "emitter-plan$opt.json"
from pathlib import Path
import slice as a,json
a.ROOTS=[a.A+'Mixed.ColorClosure',a.A+'Mixed.ColorTheory.ClosesProof',a.A+'ETape.EmitterBasic']
print(json.dumps(a.source_plan(Path('math').resolve()),sort_keys=True,indent=2))
PY
done
cmp emitter-test.txt emitter-test-O.txt
cmp emitter-plan.json emitter-plan-O.json
echo "90a68a54868ddbc9c3c66a009d13177db4b34af3e0d7753431425fed10c48f88  emitter-plan.json" | sha256sum -c -
cat emitter-test.txt
cd upstream-build
lake exe cache get $(python -c 'import json; print(" ".join(x for x in json.load(open("../emitter-plan.json"))["external"] if x.startswith("Mathlib.")))')
lake build +$N.Mixed.ColorTheory.ClosesProof:olean +$M.ColorClosure:olean
lake env lean -DwarningAsError=true -DautoImplicit=false -R "$A" -o .lake/build/lib/lean/EmitterClosing.olean "$A/EmitterClosing.lean" | tee ../emitter-axioms.log
python - <<'PY'
from pathlib import Path
out=' '.join(Path('../emitter-axioms.log').read_text().split())
expected=' '.join("'OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.curvy"+s+"' depends on axioms: [propext, Classical.choice, Quot.sound]" for s in ['OneWidth','RefinesIff','RefinesFromNode','Closing','Emitter'])
if out!=expected:
    raise ValueError(out)
PY
export CURVY_EXACT_REPLAY="$N.ETape.EmitterBasic $N.ETape.CutFam.Transport $M.Spindle.ColorCarrier $M.Spindle.BoxViaPrice $M.Spindle.Seated.ColorPrice $M.Spindle.Seated.ColorSector $M.Spindle.Seated.ColorUnram $M.Spindle.Places $M.ColorTheory.ClosesProof $M.ColorClosure EmitterClosing"
lake env lean -DwarningAsError=true "$A/ReplayExact.lean" | tee ../emitter-replay.log
lake env lean -DwarningAsError=true --run "$A/Paths.lean" EmitterClosing "$M.curvyEmitter" \
  "$M.ColorTheory.of_price" "$M.Spindle.Valid.seated" "$M.Spindle.Valid.slot_quote" \
  "$M.Spindle.Seated.color_valid" "$M.Spindle.Seated.refine" "$M.Spindle.Seated.clustered" \
  "$M.Spindle.projKit" "$M.Spindle.botPlaces" "$N.Arith.haveGroupingKit" \
  "$N.ETape.StructureAPI.proved" "$M.ScalarOffset.proved" "$M.Node.Holds.refine" \
  "$M.curvyRefinesFromNode" > ../emitter-paths.log
lake env lean -DwarningAsError=true --run "$A/Paths.lean" EmitterClosing "$M.curvyRefinesFromNode" \
  "$M.curvyRefinesIff" "$M.curvyOneWidth" "$N.ETape.Laws.evG_monic" "$N.ETape.Laws.radSG_iso" \
  "$M.Node.Holds.refine" "$M.Spindle.Seated.invariant" "$M.Spindle.Seated.cell_ev" \
  "$M.Spindle.Seated.refine" "$M.ColorTheory.of_price" "$M.Spindle.Seated.color_valid" > ../refine-paths.log
python - <<'PY'
from pathlib import Path
import os
expected=['PASS replay '+m for m in os.environ['CURVY_EXACT_REPLAY'].split()]
if Path('../emitter-replay.log').read_text().splitlines()!=expected:
    raise ValueError('replay mismatch')
M='OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.'
for name,n,absent in [('emitter',14,['curvyRefinesFromNode']),
                      ('refine',11,['Spindle.Seated.refine','ColorTheory.of_price','Spindle.Seated.color_valid'])]:
    lines=Path('../'+name+'-paths.log').read_text().splitlines()
    if len(lines)!=n or not lines[0].endswith('axioms=#[propext, Classical.choice, Quot.sound]'):
        raise ValueError(lines[:1])
    if [x for x in lines if x.startswith('unreached ')]!=['unreached '+M+s for s in absent]:
        raise ValueError(lines)
    print(lines[0])
PY
