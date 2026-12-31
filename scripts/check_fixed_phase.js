// One shard per command. Both apertures stay open in every run.
const {geometry,simulate,scalar,ok,rng}=require('./check_boolean_slit_pilot.js')(true);
const h=.5, periods=12, warmup=6, g=geometry(h,'open');
const tau=2*Math.PI;
g.groups=g.groups.slice(0,11);
for(const side of [1,-1]){
  g.groups.push(g.active.filter(a=>Math.abs(g.X[a]-14)<=.255 && Math.abs(g.Y[a]-5*side)<=1.5));
}
ok(g.groups.every(x=>x.length),'empty station');
for(const a of g.active){
  const dx=g.X[a]-12,dy=Math.abs(g.Y[a])-5;
  g.source[a]=Math.abs(dx)<3 && Math.abs(dy)<4 ?
    Math.exp(-((dx/1.1)**2)-(dy/2.5)**4) : 0;
}
// Keep the same refresh rate even for an undriven port. Both ports
// then have identical mean bath coupling across all conditions.
function drive(mode,seed){
  const rand=rng(seed);
  const phase=mode==='uniform'?tau*rand():typeof mode==='number'?mode*Math.PI/180:0;
  const signs=Array.from({length:periods+2},()=>rand()<.5?-1:1);
  g.drive=(a,t,derivative)=>{
    const bottom=g.Y[a]<0;
    if((bottom && mode==='upper')||(!bottom && mode==='lower'))return 0;
    // Change sign only at zeros of cos(t). The scalar forcing uses
    // the piecewise time derivative of the same continuous waveform.
    const sign=bottom && mode==='switch'?signs[Math.floor(t/tau+.75)]:1;
    return sign*(derivative?Math.sin:Math.cos)(t+(bottom?phase:0));
  };
  return {phase,signs:mode==='switch'?signs:undefined};
}
const modes=[0,45,90,135,180,225,270,315,'upper','lower','uniform','switch'];
function run(shard,repeat){
  ok(Number.isInteger(shard)&&shard>=0&&shard<8,'shard 0..7');
  const rows=[];
  for(let i=shard;i<64;i+=8){
    const seed=(repeat?60123817:19123817)+7919*i, phaseSeed=(0x99b51123+Math.imul(i,0x9e3779b9))>>>0;
    for(const mode of repeat?['uniform','switch']:modes){
      const schedule=drive(mode,phaseSeed);
      const ref=(i===0||typeof mode==='string'&&['uniform','switch'].includes(mode))?
        scalar(g,h,periods,warmup):undefined;
      const [plus,minus]=[1,-1].map(s=>simulate(g,h,true,seed,s,periods,warmup));
      const z=plus.map((v,j)=>v.map((x,k)=>(x-minus[j][k])/2));
      rows.push({i,seed,phaseSeed,mode,...schedule,z,ref});
    }
    console.error('finished',i);
  }
  return rows;
}
if(require.main===module)console.log(JSON.stringify(run(Number(process.argv[2]),process.argv[3]==='repeat')));
