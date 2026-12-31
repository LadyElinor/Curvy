// Frozen design for this data collection. Run directly with node.
const {geometry,simulate,scalar,ok,mag}=require('./check_boolean_slit_pilot.js')(true);
const design={pairs:64,closedPairs:8,periods:12,warmup:6,stations:[12,13,14,15,16],
  target:8,relativeTolerance:.10,minStationSNR:5,minScreenSNR:3,
  maximumPhaseNullP:.01,resamples:2000};
function run(h) {
  const output={design,h,model:"extended",cases:{}};
  for (const [index,kind] of ['free','open','upper','lower','closed'].entries()) {
    const g=geometry(h,kind);
    // Station x=16 is only measured in free space.
    g.groups=g.groups.slice(0,11);
    if(kind==='free')for(const x of design.stations)
      g.groups.push(g.active.filter(a=>Math.abs(g.X[a]-x)<=.51*h&&Math.abs(g.Y[a])<=4));
    ok(g.groups.every(a=>a.length>0),'empty station');
    const reference=scalar(g,h,design.periods,design.warmup);
    if(kind==='closed')ok(reference.every(z=>mag(z)===0),'scalar leakage');
    const pairs=[];
    for(let i=0;i<(kind==='closed'?design.closedPairs:design.pairs);i++){
      const seed=79000001+1000000*(h===1?0:1)+100000*index+997*i;
      const signs=[1,-1].map(sign=>simulate(g,h,true,seed,sign,design.periods,design.warmup));
      const delta=signs[0].map((z,j)=>z.map((x,k)=>(x-signs[1][j][k])/2));
      if(kind==='closed')ok(delta.every(z=>mag(z)===0),'Boolean leakage');
      pairs.push({seed,delta});
    }
    output.cases[kind]={pairs,reference,binSizes:g.groups.map(a=>a.length)};
    console.error(h,kind,pairs.length);
  }
  return output;
}
if(require.main===module){
  const h=Number(process.argv[2]);
  ok(h===1||h===.5,'specify spacing 1 or 0.5');
  console.log(JSON.stringify(run(h)));
}
