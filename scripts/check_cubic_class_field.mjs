// Exact integer control; run with: node scripts/check_cubic_class_field.mjs
// All intermediate integers are safely below 2^53 at the fixed limit.
function checkCubicClassField() {
  "use strict";
  const limit = 5000;
  function require(ok, msg) { if (!ok) throw new Error(msg); }
  function prime(p) { if(p<2)return false; for(let d=2;d*d<=p;d++)if(p%d===0)return false;return true; }
  function isqrt(n) { let lo=0,hi=n+1; while(hi-lo>1){let mid=Math.floor((lo+hi)/2);if(mid<=Math.floor(n/mid))lo=mid;else hi=mid;}return lo; }
  function norm(a,b) { return a*a+a*b-57*b*b; }
  function normWitness(p) {
    // u=7+w has norm -1 and 1<u<16. Rescaling by u bounds |b|² <= 64p/229.
    for(let b=0;229*b*b<=64*p;b++) for(const s of [1,-1]) {
      const d=229*b*b+4*s*p;
      if(d<0)continue;
      const c=isqrt(d);
      if(c*c===d && (c-b)%2===0) {
        const a=(c-b)/2;
        require(norm(a,b)===s*p,`invalid norm witness ${p}`);
        return [a,b,s];
      }
    }
    return null;
  }
  function multiply(a,b) { const c=Array(a.length+b.length-1).fill(0);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]+=a[i]*b[j];return c; }
  function factor(d) { const a=Array(d+1).fill(0);a[0]=1;a[d]=-1;return a; }
  function polynomial(ds) { return ds.reduce((a,d)=>multiply(a,factor(d)),[1]); }
  function equal(a,b) {return a.length===b.length&&a.every((x,i)=>x===b[i]);}
  function cycles(perm) { let seen=new Set(), ds=[];for(let i=0;i<perm.length;i++){if(seen.has(i))continue;let j=i,d=0;do{require(!seen.has(j),"not a permutation");seen.add(j);j=perm[j];d++;}while(j!==i);ds.push(d);}return ds; }
  const group=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
  function compose(a,b){return b.map(i=>a[i]);}
  function reg(g){return group.map(h=>group.findIndex(k=>equal(k,compose(g,h))));}
  function quotientOrbits(action) {
    let seen=new Set(),count=0;
    for(let i=0;i<action.length;i++){if(!seen.has(i)){count++;seen.add(i);seen.add(action[i]);}}
    return count;
  }
  const id=group[0], trans=group[2], cyc=group[3];
  const regularAtBad=Array(quotientOrbits(reg(trans))).fill(1);
  const cubicAtBad=Array(quotientOrbits(trans)).fill(1);
  const quadraticAtBad=[1];
  const table={
    inert:{d:[1,0,-1],cubic:cycles(trans),quadratic:[2],regular:cycles(reg(trans))},
    principal:{d:[1,-2,1],cubic:cycles(id),quadratic:[1,1],regular:cycles(reg(id))},
    nonprincipal:{d:[1,1,1],cubic:cycles(cyc),quadratic:[1,1],regular:cycles(reg(cyc))},
    ramified:{d:[1,-1],cubic:cubicAtBad,quadratic:quadraticAtBad,regular:regularAtBad}
  };
  for(const [type,t] of Object.entries(table)){
    const Q=factor(1), C=polynomial(t.cubic), F=polynomial(t.quadratic), M=polynomial(t.regular);
    require(equal(C,multiply(Q,t.d)),`cubic quotient ${type}`);
    require(equal(multiply(M,multiply(Q,Q)),multiply(F,multiply(C,C))),`regular decomposition ${type}`);
  }
  require(norm(7,1)===-1&&norm(5,1)===-27&&norm(6,1)===-15,"norm relations");
  const counts={inert:0,principal:0,nonprincipal:0,ramified:0};
  const cases={inert:[],principal:[],nonprincipal:[],ramified:[]};
  let checked=0;
  for(let p=2;p<=limit;p++){
    if(!prime(p))continue;
    let qroots=0,croots=0;
    for(let x=0;x<p;x++){
      if((x*x-x-57)%p===0)qroots++;
      if((x*x*x-4*x+1)%p===0)croots++;
    }
    const w=normWitness(p);
    const type=p===229?"ramified":qroots===0?"inert":w?"principal":"nonprincipal";
    const expected={ramified:2,inert:1,principal:3,nonprincipal:0}[type];
    require(qroots===(type==="ramified"?1:type==="inert"?0:2),`quadratic roots ${p}`);
    require(croots===expected,`independent cubic and class-field classifications disagree at ${p}`);
    require(type!=="inert"||!w,`inert norm witness ${p}`);
    require(type!=="ramified"||w!==null,`ramified prime must be principal ${p}`);
    counts[type]++;checked++;
    if(cases[type].length<3)cases[type].push([p,w]);
  }
  require(checked===669,"prime count");
  require(counts.inert===339&&counts.principal===107&&counts.nonprincipal===222&&counts.ramified===1,"classification totals");
  // Adversarial omission of the bad factor and of a hidden second return.
  require(!equal(polynomial(cubicAtBad),factor(1)),"omitted bad factor was accepted");
  require(!equal(table.inert.d,[1]),"trace-zero transposition was omitted");
  require(normWitness(3)===null&&normWitness(5)===null&&normWitness(37)!==null,"class witnesses");
  return {checked,counts,examples:cases,localPolynomialChecks:8,adversarialChecks:3};
}
console.log("PASS", JSON.stringify(checkCubicClassField()));
