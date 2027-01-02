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
    python $opt "$A/early_controls.py" > "early-test$opt.txt"
    python $opt - <<'PY' > "early-plan$opt.json"
from pathlib import Path
import slice as a, json
a.ROOTS=[a.A+'First.PriceClosureEarly',a.A+'IsSpectrum.ZetaMass']
print(json.dumps(a.source_plan(Path('math').resolve()),sort_keys=True,indent=2))
PY
done
cmp early-test.txt early-test-O.txt
cmp early-plan.json early-plan-O.json
echo "7a072a5d300bae6c62516362153d4bc54461b6014cd086b96c00b39ef19f742d  early-plan.json" | sha256sum -c -
cat early-test.txt
cd upstream-build
lake exe cache get $(python -c 'import json; print(" ".join(x for x in json.load(open("../early-plan.json"))["external"] if x.startswith("Mathlib.")))') > ../early-cache.log 2>&1
lake build +$N.First.PriceClosureEarly:olean +$N.IsSpectrum.ZetaMass:olean > ../early-build.log 2>&1
tail -3 ../early-build.log
: > ../early-axioms.log
for m in EarlyBudget EarlyPrice EarlyLine EarlySpectral; do
    lake env lean -DwarningAsError=true -DautoImplicit=false -R "$A" -o ".lake/build/lib/lean/$m.olean" "$A/$m.lean" | tee -a ../early-axioms.log
done
python - <<'PY'
from pathlib import Path
out=' '.join(Path('../early-axioms.log').read_text().split())
decls=['curvy'+x for x in ['Mass','Budget_le','Cancel','Read','Bound','Line_le']]
decls+=['First.curvy'+x for x in ['Witness','Samples','Scalar']]
expected=' '.join("'OAI.NumberTheory.Langlands.ArithmeticIntersections."+x+"' depends on axioms: [propext, Classical.choice, Quot.sound]" for x in decls)
if out!=expected:
    raise ValueError(out)
PY
export CURVY_EXACT_REPLAY="$N.First.Scout $N.Price.Relay $N.Price.Billed $N.Price.PrimeRows $N.Price.BillingMixed $N.HaveHorizonFrob $N.First.Aurora $N.First.EarlyEnergy $N.SpectraDefs $N.Spectrum $N.ThetaClosure $N.ScalarSupport $N.SignedClosure $N.IsSpectralEnergy.SkyExists $N.SpecSky.Selectors $N.SpecSky.SkyMass $N.SpecSky.SkyFinish $N.ModesAPI $N.ModesClosure $N.First.PriceClosureEarly $N.IsSpectrum.ZetaMass EarlyBudget EarlyPrice EarlyLine EarlySpectral"
lake env lean -DwarningAsError=true "$A/ReplayExact.lean" | tee ../early-replay.log
python - <<'PY'
import os, subprocess as sp
from pathlib import Path
expected=['PASS replay '+m for m in os.environ['CURVY_EXACT_REPLAY'].split()]
if Path('../early-replay.log').read_text().splitlines()!=expected:
    raise ValueError('replay mismatch')
prefix='OAI.NumberTheory.Langlands.'
n=prefix+'ArithmeticIntersections.'
f=n+'First.'
def paths(name, root, yes, no):
    module='EarlySpectral'
    command=['lake','env','lean','-DwarningAsError=true','--run',
             os.environ['A']+'/Paths.lean',module,root,*yes,*no]
    out=sp.check_output(command,text=True)
    Path('../early-'+name+'.log').write_text(out)
    rows=out.splitlines()
    if len(rows)!=1+len(yes)+len(no) or not rows[0].startswith(root+' declarations=') or not rows[0].endswith('axioms=#[propext, Classical.choice, Quot.sound]'):
        raise ValueError(rows[:1])
    for row,q in zip(rows[1:],yes):
        if not row.startswith(root+' -') or not row.endswith('-> '+q):
            raise ValueError(row)
    if rows[1+len(yes):]!=['unreached '+q for q in no]:
        raise ValueError(rows[1+len(yes):])
    print(rows[0],flush=True)
def names(ns, targets):
    return [ns+x for x in targets.split()]

bill=names(n,'First.Machine.Paired.relay First.scoutTheory Price.Relay.preprice '
             'Price.Preprice.spectrum_billing Price.Preliminary.billing '
             'Price.Billed.bonus Arith.Bundle.Neutral.height_pays Price.rawCross_overlap '
             'epochTheory Packet.energization haveHorizonFrob') + [
             '_private.'+n+'Price.BillingMixed.0.'+n+'Price.Preprice.profile_mixed']
analytic=names(prefix,'PNT.chebotarev PNT.heckePNT PNT.eulerPNT weilFormula')
modes=names(n,'modesTheory IsSpectralEnergy.sky SpecSky.exact_energy SpecSky.heavy '
              'SpecSky.Exact.finish resolverTheory IsSpectralPair.eq_spectralMeasure signedTheory PackedRep.scalar thetaB_zero_iff')
later=names(n,'Price.pricingTheory_of First.WidthTheory.upgrade')
zeta=n+'IsSpectrum.zeta_mass'
paths('Early',f+'earlyTheory',names(f,'sunrise earlyEnergyTheory aurora')+bill+analytic+modes,
      later+[zeta,f+'curvyWitness'])
paths('Witness',f+'curvyWitness',bill+analytic+[n+'Price.Billed.finite_step'],
      later+[zeta,f+'earlyTheory',n+'modesTheory',n+'thetaB_zero_iff'])
paths('Bound',f+'curvySamples',names(n,'First.curvyWitness curvyBound curvyRead curvyMass '
      'curvyBudget_le IsSpectralEnergy.eq_spectralEnergy')+modes,
      later+[zeta,f+'earlyTheory'])
paths('Scalar',f+'curvyScalar',[f+'earlyTheory',zeta,prefix+'Explicit.uniqueness',
      f+'curvySamples',n+'curvyLine_le'],later)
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
