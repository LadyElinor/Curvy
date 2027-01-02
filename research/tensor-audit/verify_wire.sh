#!/usr/bin/env bash
# Run from the parent of Curvy, math, upstream-build and lean434.
set -euo pipefail
export PATH="$PWD/lean434/bin:$PATH" LEAN_NUM_THREADS=6 A=$PWD/Curvy/research/tensor-audit N=OAI.NumberTheory.Langlands.ArithmeticIntersections
L=OAI.NumberTheory.Langlands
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
    python $opt "$A/wire_controls.py" > "wire-test$opt.txt"
    python $opt - <<'PY' > "wire-plan$opt.json"
from pathlib import Path
import slice as a, json
a.ROOTS=[a.A+'Price.Billed',a.A+'HaveHorizonFrob']
print(json.dumps(a.source_plan(Path('math').resolve()),sort_keys=True,indent=2))
PY
done
cmp wire-test.txt wire-test-O.txt
cmp wire-plan.json wire-plan-O.json
echo "db208d96a2a4acc44f2dd673ea4a59d62cf911e04aec997f80c4fe8c936fe716  wire-plan.json" | sha256sum -c -
cat wire-test.txt
cd upstream-build
lake exe cache get $(python -c 'import json; print(" ".join(x for x in json.load(open("../wire-plan.json"))["external"] if x.startswith("Mathlib.")))') > ../wire-cache.log 2>&1
lake build +$N.Price.Billed:olean +$N.HaveHorizonFrob:olean > ../wire-build.log 2>&1
tail -3 ../wire-build.log
: > ../wire-axioms.log
for m in EnergyCap HorizonChange WireBilling; do
    lake env lean -DwarningAsError=true -DautoImplicit=false -R "$A" -o ".lake/build/lib/lean/$m.olean" "$A/$m.lean" | tee -a ../wire-axioms.log
done
python - <<'PY'
from pathlib import Path
out=' '.join(Path('../wire-axioms.log').read_text().split())
p='Price.curvy'
decls=[p+x for x in ['ScaleTest','StepBound','Endpoint','UniformCap']]
decls+=['curvyHorizonTail','curvyHorizonChange','curvyPuncture',p+'Billing']
expected=' '.join("'OAI.NumberTheory.Langlands.ArithmeticIntersections."+x+"' depends on axioms: [propext, Classical.choice, Quot.sound]" for x in decls)
if out!=expected:
    raise ValueError(out)
PY
export CURVY_EXACT_REPLAY="$N.EnergyProfile $N.Arith.Bundle.HeightExcess $N.Price.StepBound $N.Price.Wire $N.Height $N.Price.Billed $N.HorizonLaw $L.ArtinLaw $N.Horizon $L.WeilClosure $L.PNT.ClosureEuler $L.GlobalTateClosure $L.PNT.HeckeVP.HeckeRegion $L.PNT.Hecke $L.PNT.ChebStep.Price $L.PNT.ChebStep.PriceBound $L.PNT.Price $L.PNT.ClosureChebotarev $N.HaveHorizonFrob EnergyCap HorizonChange WireBilling"
lake env lean -DwarningAsError=true "$A/ReplayExact.lean" | tee ../wire-replay.log
python - <<'PY'
import os, subprocess as sp
from pathlib import Path
expected=['PASS replay '+m for m in os.environ['CURVY_EXACT_REPLAY'].split()]
if Path('../wire-replay.log').read_text().splitlines()!=expected:
    raise ValueError('replay mismatch')
prefix='OAI.NumberTheory.Langlands.'
n=prefix+'ArithmeticIntersections.'
p=n+'Price.'
t=prefix+'PNT.'
def paths(name, root, yes, no, module='WireBilling'):
    command=['lake','env','lean','-DwarningAsError=true','--run',
             os.environ['A']+'/Paths.lean',module,root,*yes,*no]
    out=sp.check_output(command,text=True)
    Path('../wire-'+name+'.log').write_text(out)
    rows=out.splitlines()
    if len(rows)!=1+len(yes)+len(no) or not rows[0].startswith(root+' declarations=') or not rows[0].endswith('axioms=#[propext, Classical.choice, Quot.sound]'):
        raise ValueError(rows[:1])
    for row,q in zip(rows[1:],yes):
        if not row.startswith(root+' -') or not row.endswith('-> '+q):
            raise ValueError(row)
    if rows[1+len(yes):]!=['unreached '+q for q in no]:
        raise ValueError(rows[1+len(yes):])
    print(rows[0],flush=True)
stage=[n+'PrimeMotion.Valid.existsWireLaw',n+'EpochTheory.stage',
       n+'Packet.Energization.exists_energized',n+'Packet.Stage.Energized.slot_eq']
supply=[p+'Preliminary.billing',p+'Preliminary.goodWire_of_grouping',
        p+'Billed.energyCap',p+'Billed.bumps',p+'Billed.finite_step',
        p+'IsSlots.step_rational',p+'step_bound',n+'Palette.ArtinColors.horizon',
        n+'HaveHorizonFrob.law_good',n+'HaveHorizonFrob.finite']+stage
paths('Uniform',p+'curvyUniformCap',
      [p+'curvyEndpoint',p+'curvyStepBound',p+'step_bound',p+'Billed.pays'],
      [p+'Preliminary.billing',p+'Billed.energyCap',p+'IsSlots.step_rational']+stage,'EnergyCap')
paths('Change',n+'curvyHorizonChange',[n+'curvyHorizonTail',n+'horizonSum'],
      [n+'horizonFrob',t+'Chebotarev.standard'],'HorizonChange')
paths('Billing',p+'curvyBilling',supply+[n+'haveHorizonFrob',n+'horizonFrob',t+'chebotarev',prefix+'weilFormula'],
      [n+'curvyPuncture',n+'HaveHorizonFrob.law'])
paths('Puncture',n+'curvyPuncture',[n+'curvyHorizonChange',n+'haveHorizonFrob',
      n+'HaveHorizonFrob.law',n+'horizonFrob',t+'chebotarev',prefix+'weilFormula'],
      [n+'HaveHorizonFrob.law_good',p+'Preliminary.billing'])
paths('Chebotarev',t+'chebotarev',[t+x for x in ['ChebStep.qualitative','HeckeVP.finite_law',
      'pricedReciprocity','ChebStep.priced','heckePNT','HeckeVP.law','eulerPNT']]+
      [prefix+x for x in ['weilFormula','globalTate','globalReciprocity','localReciprocity','localRamificationLaw']]+
      ['OAI.Analysis.Langlands.hadamard'],[n+'haveHorizonFrob',p+'Preliminary.billing'])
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
