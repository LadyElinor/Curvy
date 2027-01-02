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
    python $opt "$A/epoch_controls.py" > "epoch-test$opt.txt"
    python $opt - <<'PY' > "epoch-plan$opt.json"
from pathlib import Path
import slice as a, json
a.ROOTS=[a.A+'EpochClosure',a.A+'Packet.EnergizationClosure']
print(json.dumps(a.source_plan(Path('math').resolve()),sort_keys=True,indent=2))
PY
done
cmp epoch-test.txt epoch-test-O.txt
cmp epoch-plan.json epoch-plan-O.json
echo "69cfb6dc711e94c5a8197102d68c26a7edee7603b6a44dbe9316c9e8143191d6  epoch-plan.json" | sha256sum -c -
cat epoch-test.txt
cd upstream-build
lake exe cache get $(python -c 'import json; print(" ".join(x for x in json.load(open("../epoch-plan.json"))["external"] if x.startswith("Mathlib.")))') > ../epoch-cache.log 2>&1
lake build +$N.EpochClosure:olean +$N.Packet.EnergizationClosure:olean > ../epoch-build.log 2>&1
tail -3 ../epoch-build.log
: > ../epoch-axioms.log
for m in EpochComparison EpochPrice EpochCertified EpochRefinement; do
    lake env lean -DwarningAsError=true -DautoImplicit=false -R "$A" -o ".lake/build/lib/lean/$m.olean" "$A/$m.lean" | tee -a ../epoch-axioms.log
done
python - <<'PY'
from pathlib import Path
out=' '.join(Path('../epoch-axioms.log').read_text().split())
decls=['Epoch.curvy'+x for x in ['LengthLimit','Compare','Realization','Reindex']]
decls+=['curvy'+x for x in ['Charge_eq','Excess_eq','History','Relax','Intercept','InterceptIff','Certified','Nominal','Obstruction']]
expected=' '.join("'OAI.NumberTheory.Langlands.ArithmeticIntersections."+x+"' depends on axioms: [propext, Classical.choice, Quot.sound]" for x in decls)
if out!=expected:
    raise ValueError(out)
PY
export CURVY_EXACT_REPLAY="$N.Epoch.Placement $N.Epoch.Echo $N.Epoch.Bonuses $N.Epoch.Translation $N.Epoch.Source $N.Epoch.Source.SourceIndisc $N.Epoch.Bands $N.Epoch.Assemble $N.Epoch.Seed $N.Packet.Space.SpaceULClosure $N.Packet.Outcome.Image $N.Packet.StabilizeConstruction.StabilizeClosure $N.Packet.OutcomeClosure $N.EpochTheory $N.EpochClosure $N.Packet.Energization $N.Packet.Slots.Triangle $N.Packet.TailBasic $N.Packet.SlotMap $N.Packet.Slots.SeamsMap $N.Packet.StageSat $N.Packet.Stage.PriceAssembly $N.Packet.PricingClosure $N.Packet.Rows.Cost $N.Packet.Rows.StageCost $N.Packet.Rows.InterpolationEnd $N.Packet.Rows.Alike $N.Law.Relax $N.Law.InterpolationClosure $N.Packet.Certificate $N.Packet.CertificationVia $N.Packet.EnergizationClosure EpochComparison EpochPrice EpochCertified EpochRefinement"
lake env lean -DwarningAsError=true "$A/ReplayExact.lean" | tee ../epoch-replay.log
python - <<'PY'
import os, subprocess as sp
from pathlib import Path
expected=['PASS replay '+m for m in os.environ['CURVY_EXACT_REPLAY'].split()]
if Path('../epoch-replay.log').read_text().splitlines()!=expected:
    raise ValueError('replay mismatch')
prefix='OAI.NumberTheory.Langlands.'
n=prefix+'ArithmeticIntersections.'
p=n+'Packet.'
e=n+'Epoch.'
def paths(name, root, yes, no, module='EpochCertified'):
    command=['lake','env','lean','-DwarningAsError=true','--run',
             os.environ['A']+'/Paths.lean',module,root,*yes,*no]
    out=sp.check_output(command,text=True)
    Path('../epoch-'+name+'.log').write_text(out)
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

paths('Placement',e+'curvyReindex',
      names(e,'curvyCompare curvyLengthLimit Source.indisc clock_indisc'),
      names(e,'assemble assemble_full'),'EpochComparison')
paths('History',n+'curvyHistory',
      [n+'curvyExcess_eq',n+'curvyCharge_eq',p+'Stage.Energized.cost_eq',p+'Stage.Energized.slot_eq'],
      [n+'epochTheory',p+'certification',n+'curvyIntercept',n+'curvyRelax'])
paths('Epoch',n+'epochTheory',
      [n+'epochTheory_of',p+'outcomeAPI',p+'Space.ulExists',p+'Outcome.gauge_image']+
      names(e,'Seed.source_slot Source.gauges_zero Source.slots_zero assemble assemble_full band_scale '
              'band_pays Source.indisc reads_indisc echo fresh_exact active_exact translates indisc '
              'clock_indisc clock_gap orderFrame'),[p+'certification',p+'energization'])
paths('Certificate',p+'certification',
      names(p,'certifyVia tailTheory satTheory sectionTheory detection stabilization matchPricing '
              'Stage.priced_seed Stage.ul_sat Stage.ul_indisc Stage.ul_number Stage.energized_ul '
              'Space.exists_diag_omega Rows.certify_sat Rows.alike Rows.results_of_rows '
              'Rows.Results.energized Rows.CostData.unique Rows.restriction Rows.cancel')+
      names(n,'Law.theory recoveryTheory Law.Theory.heightLaw Law.Source.relax_affine'),
      [n+'epochTheory',p+'energization'])
paths('Combined',n+'curvyCertified',
      names(n,'epochTheory EpochTheory.stage Packet.certification Packet.Certification.certify '
              'curvyRelax curvyHistory curvyIntercept curvyExcess_eq Epoch.clock_indisc '
              'Packet.Rows.Results.energized Packet.Stage.ul_number'),
      [p+'energization',n+'curvyInterceptIff'])
paths('Refinement',n+'curvyObstruction',
      names(n,'curvyNominal curvyRelax curvyExcess_eq Packet.Slots.number_map Packet.Slots.map_tri '
              'Packet.Slots.map_triOn Packet.Cut.map_span'),
      [n+'epochTheory',p+'certification',n+'curvyCertified',n+'curvyInterceptIff'],'EpochRefinement')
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
