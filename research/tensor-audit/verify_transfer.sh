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
pins=json.load(open(a.HERE/'emitter-receipt.json'))['dependencies']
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
    python $opt "$A/transfer_controls.py" > "transfer-test$opt.txt"
    python $opt - <<'PY' > "transfer-plan$opt.json"
from pathlib import Path
import slice as a, json
a.ROOTS=[a.A+'Mixed.'+m for m in ['Static','Finish.SimultaneousTransfer','Finish.Average','AggClose','TransferHub','TransferLane','TransferTight']]+[a.A+'Arith.HaveCanSpec.CanSpecClosure',a.L+'Base.HaveHome']
print(json.dumps(a.source_plan(Path('math').resolve()),sort_keys=True,indent=2))
PY
done
cmp transfer-test.txt transfer-test-O.txt
cmp transfer-plan.json transfer-plan-O.json
echo "942b724f69f0711df871236677f516683d76d6a1b1c007d2ece976ee87b320f3  transfer-plan.json" | sha256sum -c -
cat transfer-test.txt
cd upstream-build
lake exe cache get $(python -c 'import json; print(" ".join(x for x in json.load(open("../transfer-plan.json"))["external"] if x.startswith("Mathlib.")))') > ../transfer-cache.log 2>&1
lake build +$M.Static:olean +$M.Finish.Average:olean +$M.Finish.SimultaneousTransfer:olean +$M.AggClose:olean +$N.Arith.HaveCanSpec.CanSpecClosure:olean +OAI.NumberTheory.Langlands.Base.HaveHome:olean > ../transfer-build.log 2>&1
tail -3 ../transfer-build.log
lake env lean -DwarningAsError=true -DautoImplicit=false -R "$A" -o .lake/build/lib/lean/FieldTransfer.olean "$A/FieldTransfer.lean" | tee ../transfer-axioms.log
python - <<'PY'
from pathlib import Path
out=' '.join(Path('../transfer-axioms.log').read_text().split())
expected=' '.join("'OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.curvy"+s+"' depends on axioms: [propext, Classical.choice, Quot.sound]" for s in ['SlotIff','ApproxRefines','PairRefines','Hub','Neutrals','Static'])
if out!=expected:
    raise ValueError(out)
PY
export CURVY_EXACT_REPLAY="$N.Arith.Cut $N.Arith.Passage.Total $M.SimultaneousTransfer $M.TransferTight $M.TransferLane $M.TransferHub $M.Finish.SimultaneousTransfer $M.FinHub $M.Finish.Average $M.AggClose $M.Assemble $M.ScalarAssembly.Scalar $M.Static $N.Arith.HaveCanSpec.CanSpecClosure OAI.NumberTheory.Langlands.Base.HaveHome FieldTransfer"
lake env lean -DwarningAsError=true "$A/ReplayExact.lean" | tee ../transfer-replay.log
python - <<'PY'
import os, subprocess as sp
from pathlib import Path
expected=['PASS replay '+m for m in os.environ['CURVY_EXACT_REPLAY'].split()]
if Path('../transfer-replay.log').read_text().splitlines()!=expected:
    raise ValueError('replay mismatch')
prefix='OAI.NumberTheory.Langlands.'
n=prefix+'ArithmeticIntersections.'
m=n+'Mixed.'
a=n+'Arith.'
def paths(name, yes, no):
    root=m+'curvy'+name
    command=['lake','env','lean','-DwarningAsError=true','--run',
             os.environ['A']+'/Paths.lean','FieldTransfer',root,*yes,*no]
    out=sp.check_output(command,text=True)
    Path('../transfer-'+name+'.log').write_text(out)
    rows=out.splitlines()
    if len(rows)!=1+len(yes)+len(no) or not rows[0].startswith(root+' declarations=') or not rows[0].endswith('axioms=#[propext, Classical.choice, Quot.sound]'):
        raise ValueError(rows[:1])
    for row,q in zip(rows[1:],yes):
        if not row.startswith(root+' -') or not row.endswith('-> '+q):
            raise ValueError(row)
    if rows[1+len(yes):]!=['unreached '+q for q in no]:
        raise ValueError(rows[1+len(yes):])
    print(rows[0],flush=True)
paths('ApproxRefines',
      [m+'curvySlotIff',m+'tight_slot',a+'UI.of_neutral',a+'Bridge.Cut.tendsto_dist',
       a+'Bridge.exists_Cut_of_tight',a+'Passage.totalCut_spec',n+'Price.Cheap',n+'Price.IsSlots'],
      [m+'Node.Holds.refine',m+'Palettes.Reaches',m+'Lane.works',m+'HubTransfer.lim'])
paths('PairRefines',[m+'curvyApproxRefines',m+'Node.Holds.refine'],
      [m+'Palettes.Reaches',m+'Lane.works',m+'Finish.hubTransferAPI'])
paths('Hub',[m+q for q in ['HubTransfer.lim','Finish.hubTransferAPI','hub_transfer',
      'hub_traced','tight_slot','Lane.works','Node.Holds.refine','Palettes.Reaches.fields',
      'Palettes.Reaches.win_sp','windowAPI']]+[a+'LimitSpecAPI.proved'],
      [m+'curvyPairRefines',m+'Finish.avgHubAPI',m+'Finish.spindleTransferAPI'])
paths('Static',[m+q for q in ['curvyNeutrals','staticAssembly','ScalarAssembly.splice_valid','ScalarAssembly.cofinal\'',
      'Agg.canAssemble','Agg.CanAssemble.spindle','Agg.CanAssemble.hub','Agg.CanAssemble.steps',
      'Finish.avgHubAPI','aggAPI','Finish.hubTransferAPI','hub_transfer','hub_traced','tight_slot',
      'HubTransfer.lim','Lane.works','Node.Holds.refine','Palettes.Reaches.fields','windowAPI']]+
      [a+'LimitSpecAPI.proved',a+'HaveCanSpec.proved',prefix+'Base.haveHome'],
      [m+'curvyPairRefines',m+'Finish.spindleTransferAPI'])
PY

cd ..
cd Curvy
python3 - <<'PY'
import subprocess, sys
from scripts.verify import CONTROLS
if len(CONTROLS)!=34:raise ValueError('review changed control list')
for c in CONTROLS:
    f="scripts/check_"+c+".py"
    subprocess.run([sys.executable,f],check=True)
    t=subprocess.run([sys.executable,"-O",f],capture_output=True,text=True)
    if not t.returncode or 'PASS' in t.stdout or 'Run without -O' not in t.stderr:
        raise ValueError(c)
print("PASS",len(CONTROLS),"Curvy controls and optimization refusals")
PY
