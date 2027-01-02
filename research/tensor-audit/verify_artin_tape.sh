#!/usr/bin/env bash
# Run from the workspace containing Curvy, lean434, upstream-build and math.
# Keep the upstream compiler and Lake scoped to this process.
set -euo pipefail
export PATH="$PWD/lean434/bin:$PATH" LEAN_NUM_THREADS=2
A=$PWD/Curvy/research/tensor-audit
B=OAI.NumberTheory.Langlands
N=$B.ArithmeticIntersections
cd upstream-build

python - <<'PY'
import json, subprocess
from pathlib import Path
if '5045d0056413266e57c625dcd7c365b10e377c52' not in subprocess.check_output(['lean','--version'],text=True):
    raise ValueError('wrong Lean compiler')
if not Path('OAI').samefile('../math/lean/OAI'):
    raise ValueError('expected a link to the pinned OAI sources')
full={x['name']:x['rev'] for x in json.load(open('../math/lean/lake-manifest.json'))['packages'] if 'rev' in x}
subset=json.load(open('lake-manifest.json'))['packages']
if len(subset)!=9: raise ValueError('wrong dependency count')
for p in subset:
    name=p['name']
    rev=subprocess.check_output(['git','rev-parse','HEAD'],cwd=Path('.lake/packages')/name,text=True).strip()
    if rev!=full[name] or rev!=p['rev']: raise ValueError(name)
    print(name,rev)
PY
for opt in '' -O; do
  python $opt "$A/artin_tape_plan.py" ../math > "../tape-plan$opt.json"
  python $opt "$A/artin_tape_controls.py" > "../tape-controls$opt.txt"
done
cmp ../tape-plan.json ../tape-plan-O.json
cmp ../tape-controls.txt ../tape-controls-O.txt
echo '540c83af0cdf27648e02e6a1455209859576fbcc257ea7d4bead5242c97956e3  ../tape-plan.json' | sha256sum -c -
cat ../tape-controls.txt
lake build +$N.DualNarrow:olean +$N.Tape.Label.ArtinPhase:olean +$B.FundamentalCurve.ArtinProof:olean
lake build +$N.Mixed.DualSpindle.Good.DualClosing:olean +$N.Arith.HaveGroupingKit:olean
lake build +$N.ETape.Turns:olean +$N.ETape.ClosureLocal:olean +$N.Arith.HaveCanSpec.CanSpecClosure:olean
lake env lean -DwarningAsError=true -DautoImplicit=false -R "$A" -o .lake/build/lib/lean/ArtinTape.olean "$A/ArtinTape.lean" | tee ../artin-axioms.log
python - <<'PY'
from pathlib import Path
output=' '.join(Path('../artin-axioms.log').read_text().split())
expected=' '.join("'OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.curvyArtin"+s+"' depends on axioms: [propext, Classical.choice, Quot.sound]" for s in ['Tape','Family','Levels','Cells','Local'])
if output!=expected:
    raise ValueError(output)
PY
CURVY_EXACT_REPLAY="$N.ETape.Valid.ReverseValid $N.ETape.Turns $N.ETape.ReversalLocalAPI.LocalTurns $N.Mixed.EmitterArtin $N.Mixed.DualSpindle.Good.DualClosing $N.DualNarrow $N.Tape.Label.ArtinPhase $B.FundamentalCurve.ArtinProof ArtinTape" lake env lean -DwarningAsError=true "$A/ReplayExact.lean"
M=$N.Mixed
lake env lean -DwarningAsError=true --run "$A/Paths.lean" ArtinTape $M.curvyArtinLevels $M.curvyArtinFamily $M.curvyArtinTape $N.ETape.Valid.rev_full $N.ETape.Color.Valid.rev_priced $N.ETape.ReversalLocalAPI.proved $M.emitter_artin $N.Tape.Label.Artin.back $N.Tape.Label.narrow_qdeg $N.Tape.Label.Priced.separation $B.Base.horizon_artin $N.Tape.Label.Phase.isLevel $N.PrimeMotion.IsLevel.exists_witness $B.Base.HaveArtinLabel.exists_tape > ../artin-levels.log
lake env lean -DwarningAsError=true --run "$A/Paths.lean" ArtinTape $M.curvyArtinLocal $M.curvyArtinTape $B.Base.res_artin $N.HaveHorizonFrob $N.PrimeMotion.IsLevel.exists_witness > ../artin-local-path.log
python - <<'PY'
from pathlib import Path
ns='OAI.NumberTheory.Langlands.'
a=ns+'ArithmeticIntersections.'
for name, expected, size in [
 ('artin-levels', [a+'PrimeMotion.IsLevel.exists_witness',ns+'Base.HaveArtinLabel.exists_tape'],14),
 ('artin-local-path', [a+'HaveHorizonFrob',a+'PrimeMotion.IsLevel.exists_witness'],5)]:
 lines=Path('../'+name+'.log').read_text().splitlines()
 if len(lines)!=size or not lines[0].endswith('axioms=#[propext, Classical.choice, Quot.sound]'):
    raise ValueError(lines[:1])
 if [s for s in lines if s.startswith('unreached ')] != ['unreached '+s for s in expected]:
    raise ValueError(lines)
 print(lines[0])
PY
