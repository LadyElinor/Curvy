// Exact integer controls. Run: node scripts/check_class_group_certificates.mjs
function checkClassGroupCertificates() {
  "use strict";
  const check=(b,msg)=>{if(!b)throw Error(msg);};
  const v=(a,b)=>[BigInt(a),BigInt(b)];
  const sum=(x,y)=>[x[0]+y[0],x[1]+y[1]];
  const scale=(k,x)=>x.map(a=>BigInt(k)*a);
  const equal=(x,y)=>x[0]===y[0]&&x[1]===y[1];
  const mul=([a,b],[c,d])=>[a*c+57n*b*d,a*d+b*c+b*d];
  const norm=([a,b])=>a*a+a*b-57n*b*b;
  const det=(x,y)=>x[0]*y[1]-x[1]*y[0];
  const abs=x=>x<0n?-x:x;
  const P=(p,r)=>[v(p,0),v(-r,1)];
  const product=(x,y)=>x.flatMap(a=>y.map(b=>mul(a,b)));
  const gamma=a=>[a,mul(a,v(0,1))];
  function combination(gs,cs){return gs.reduce((z,g,i)=>sum(z,scale(cs[i],g)),v(0,0));}
  function membership(g,B){
    const d=det(B[0],B[1]);if(d===0n)return false;
    const k=det(g,B[1]),l=det(B[0],g);
    return k%d===0n&&l%d===0n&&equal(combination(B,[k/d,l/d]),g);
  }
  // For P31^3 use the four symmetric products (the other four are duplicates).
  const [x,y]=P(3,1);
  const cubes=[mul(mul(x,x),x),mul(mul(x,x),y),mul(mul(x,y),y),mul(mul(y,y),y)];
  const rels=[
    {n:"P31^3=(5+w)",gs:cubes,B:gamma(v(5,1)),rev:[[-118,0,19,1],[-4,1,1,0]]},
    {n:"P30*P54=(6+w)",gs:product(P(3,0),P(5,4)),B:gamma(v(6,1)),rev:[[2,2,-1,0],[7,4,-1,0]]},
    {n:"P30*P31=(3)",gs:product(P(3,0),P(3,1)),B:gamma(v(3,0)),rev:[[-6,0,0,1],[0,0,1,0]]},
    {n:"P52*P54=(5)",gs:product(P(5,2),P(5,4)),B:gamma(v(5,0)),rev:[[1,2,-2,0],[4,9,-8,0]]}
  ];
  let containments=0;
  for(const r of rels) {
    for(const g of r.gs){check(membership(g,r.B),r.n+" forward");containments++;}
    for(let i=0;i<2;i++){check(equal(combination(r.gs,r.rev[i]),r.B[i]),r.n+" reverse");containments++;}
  }
  // Actual residue root sets and norm relations.
  for(const [p,expected] of [[2,[]],[3,[0,1]],[5,[2,4]],[7,[]]]) {
    const actual=[];for(let r=0;r<p;r++)if((r*r-r-57)%p===0)actual.push(r);
    check(JSON.stringify(actual)===JSON.stringify(expected),"quadratic roots "+p);
  }
  check(norm(v(7,1))===-1n&&norm(v(5,1))===-27n&&norm(v(6,1))===-15n,"norms");
  check(equal(mul(v(7,1),v(-8,1)),v(1,0)),"unit inverse");
  const step=([a,b])=>[-8n*a+57n*b,a-7n*b];
  const normalize=([a,b])=>{
    if(b<0n){a=-a;b=-b;}
    if(2n*a+b<0n)a=-a-b;
    return [a,b];
  };
  function descend(z){
    const n=abs(norm(z));check(n>=1n&&n<=14n,"descent domain");
    let k=0;
    for(;;){
      z=normalize(z);
      check(abs(norm(z))===n,"norm lost in normalization");
      const [a,b]=z;
      if(b===0n){check(a*a===n,"terminal square");return k;}
      check(6n*b<a&&a<8n*b,"descent bounds");
      const zp=step(z);
      check(abs(zp[1])<b&&norm(zp)===-norm(z),"descent failed");
      z=zp;k++;
    }
  }
  let transformChecks=0,smallCases=0;
  for(let a=-140;a<=140;a++)for(let b=-140;b<=140;b++){
    const z=v(a,b);
    check(equal(step(z),mul(z,v(-8,1))),"step multiplication");
    check(norm(step(z))===-norm(z),"step norm");
    check(norm(normalize(z))===norm(z),"normalization");
    transformChecks++;
    const n=abs(norm(z));
    if(n>=1n&&n<=14n){descend(z);smallCases++;}
  }
  // Huge exact Pell-type positive controls, not representability evidence for non-squares.
  let longCases=0,maxSteps=0;
  for(let root=1;root<=3;root++) {
    for(const unit of [v(7,1),v(-8,1)]) {
      let z=v(root,0);
      for(let k=1;k<=40;k++){
        z=mul(z,unit);
        const s=descend(z);
        check(s===k,"unexpected unit-orbit descent length");
        maxSteps=Math.max(maxSteps,s);longCases++;
      }
    }
  }
  check(!membership(rels[0].gs[0],gamma(v(4,1))),"mutation: wrong generator accepted");
  check(!equal(combination(rels[0].gs,[-117,0,19,1]),rels[0].B[0]),"mutation: wrong reverse coefficient");
  check(norm(v(-7,1))!==-1n,"mutation: wrong unit");
  return {relations:rels.length,containments,transformChecks,smallCases,longCases,maxSteps,mutations:3};
}
console.log("PASS", JSON.stringify(checkClassGroupCertificates()));
