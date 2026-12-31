// Direct Boolean paired-source pilot. Run: node scripts/check_boolean_slit_pilot.js
function experiment(kernelOnly=false){
 const dirs=[[1,0],[0,1],[-1,1],[-1,0],[0,-1],[1,-1]],c=Math.SQRT1_2,K=2*Math.PI/8,w=c*K,T=2*Math.PI/w;
 const ok=(b,s)=>{if(!b)throw Error(s)},sq=x=>x*x,mag=z=>sq(z[0])+sq(z[1]),mean=a=>a.reduce((s,x)=>s+x,0)/a.length;
 function rng(seed){let x=seed|0;return()=>{x^=x<<13;x^=x>>>17;x^=x<<5;return(x>>>0)/4294967296}}
 const pop=Array.from({length:64},(_,s)=>dirs.reduce((a,_,i)=>a+((s>>i)&1),0));
 function mom(s){return [pop[s],...[0,1].map(j=>dirs.reduce((a,d,i)=>a+d[j]*((s>>i)&1),0))].join(",")}
 function tables(ext){let p=Array.from({length:64},(_,i)=>i);
 for(let[a,b]of [[9,18],[18,36],[36,9],[54,45],[45,27],[27,54],[21,42],[42,21]])p[a]=b;
 if(ext)for(let[a,b]of [[11,38],[13,22],[19,37],[25,52],[26,44],[41,50]]){ok(p[a]===a&&p[b]===b,"untouched");p[a]=b;p[b]=a}
 let m=p.slice();p.forEach((a,i)=>m[a]=i);for(let i=0;i<64;i++)ok(m[p[i]]===i&&mom(p[i])===mom(i)&&mom(m[i])===mom(i),"collision");return[p,m]}
 function geometry(h,kind){
 const ny=Math.ceil(32/(h*Math.sqrt(3)/2))+3,nx=Math.ceil(80/h)+3,N=nx*ny;
 let active=[],solid=new Uint8Array(N),X=new Float64Array(N),Y=new Float64Array(N),source=new Float64Array(N),sigma=new Float64Array(N),bath=new Float64Array(N),dest=new Int32Array(N*6),bit=new Uint8Array(N*6);
 for(let i=0;i<nx;i++)for(let j=0;j<ny;j++){let a=i*ny+j,y=(j-Math.floor(ny/2))*h*Math.sqrt(3)/2,x=(i-Math.floor(nx/2))*h+y/Math.sqrt(3)+24;X[a]=x;Y[a]=y;
 let outside=x<0||x>48||Math.abs(y)>16||i===0||j===0||i===nx-1||j===ny-1,wall=kind!=="free"&&Math.abs(x-16)<=.8&&(kind==="closed"||((kind==="lower"||Math.abs(y-5)>1.5)&&(kind==="upper"||Math.abs(y+5)>1.5)));
 solid[a]=outside||wall?1:0;if(solid[a])continue;active.push(a);source[a]=Math.abs(x-8)<3&&Math.abs(y)<12?Math.exp(-sq((x-8)/1.1)-Math.pow(y/9,8)):0;
 let edge=Math.min(x,48-x,16-y,16+y);sigma[a]=2*sq(Math.max(0,Math.min(1,(5-edge)/5)));bath[a]=1-Math.exp(-sigma[a]*h)}
 let used=new Uint8Array(N*6);for(let a of active)for(let i=0;i<6;i++){let b=a+dirs[i][0]*ny+dirs[i][1],q=solid[b]?(i+3)%6:i;if(solid[b])b=a;dest[a*6+i]=b;bit[a*6+i]=1<<q;ok(!used[b*6+q],"duplicate stream slot");used[b*6+q]=1;if(kind==="closed")ok((X[a]<16)===(X[b]<16),"wall crossing")}
 for(let a of active)for(let i=0;i<6;i++)ok(used[a*6+i]===1,"missing stream slot");
 let ys=Array.from({length:11},(_,i)=>-10+2*i),groups=[...ys.map(y=>active.filter(a=>Math.abs(X[a]-32)<=h*.51&&Math.abs(Y[a]-y)<=1)),...[12,14].map(x=>active.filter(a=>Math.abs(X[a]-x)<=h*.51&&Math.abs(Y[a])<=4))];ok(groups.every(g=>g.length),"empty detector");return{N,active,source,sigma,bath,dest,bit,groups,ys,X,Y}}
 function simulate(g,h,ext,seed,sign,periods=6,warmup=4){let{N,active,source,bath,dest,bit,groups}=g,rand=rng(seed),[p,m]=tables(ext),s=new Uint8Array(N),v=new Uint8Array(N);for(let a of active)s[a]=Math.floor(rand()*64);
 let nt=Math.ceil(periods*T/h),start=Math.ceil(warmup*T/h),out=groups.map(()=>[0,0]);
 for(let t=0;t<nt;t++){v.fill(0);let phase=w*(t+1)*h,cs=Math.cos(phase),sn=Math.sin(phase);
 for(let a of active){let z=(rand()<.5?p:m)[s[a]],j=a*6;for(let i=0;i<6;i++)if(z&(1<<i))v[dest[j+i]]|=bit[j+i]}
 // Random consumption independent of sign and occupancy.
 for(let a of active){if(bath[a]>0&&rand()<bath[a])v[a]=Math.floor(rand()*64);if(source[a]>0&&rand()<.4*h*source[a]){let mask=0,prob=.5+sign*.15*(g.drive ? g.drive(a,phase,false) : cs);for(let i=0;i<6;i++)if(rand()<prob)mask|=1<<i;v[a]=mask}}
 [s,v]=[v,s];if(t>=start)for(let i=0;i<groups.length;i++){let z=0;for(let a of groups[i])z+=pop[s[a]]-3;z*=2/((nt-start)*groups[i].length);out[i][0]+=z*cs;out[i][1]+=z*sn}}
 return out}
 function scalar(g,h,periods=6,warmup=4){let{N,active,source,sigma,dest,groups}=g,dt=h/2,nt=Math.ceil(periods*T/dt),start=Math.ceil(warmup*T/dt),u=new Float64Array(N),p=new Float64Array(N),v=new Float64Array(N),out=groups.map(()=>[0,0]);
 for(let t=0;t<nt;t++){let phase=w*(t+1)*dt,cs=Math.cos(phase),sn=Math.sin(phase);for(let a of active){let lap=0;for(let i=0;i<6;i++)lap+=u[dest[a*6+i]]-u[a];v[a]=(2*u[a]-(1-sigma[a]*dt/2)*p[a]+dt*dt*(c*c*(2/3)*lap/(h*h)-w*.006*(g.drive && source[a] ? g.drive(a,phase,true) : sn)*source[a]))/(1+sigma[a]*dt/2)}
 [p,u,v]=[u,v,p];if(t>=start)for(let i=0;i<groups.length;i++){let z=0;for(let a of groups[i])z+=u[a];z*=2/((nt-start)*groups[i].length);out[i][0]+=z*cs;out[i][1]+=z*sn}}return out}
 function summary(pairs){let n=pairs.length,mu=pairs[0].map((_,i)=>[mean(pairs.map(a=>a[i][0])),mean(pairs.map(a=>a[i][1]))]),se=mu.map((z,i)=>Math.sqrt(pairs.reduce((s,a)=>s+mag([a[i][0]-z[0],a[i][1]-z[1]]),0)/(n*(n-1))));
 let power=mu.map((z,i)=>mag(z)-sq(se[i])),snr=Math.sqrt(mu.slice(0,11).reduce((s,z)=>s+mag(z),0)/se.slice(0,11).reduce((s,x)=>s+sq(x),0)),phase=Math.atan2(mu[12][1]*mu[11][0]-mu[12][0]*mu[11][1],mu[12][0]*mu[11][0]+mu[12][1]*mu[11][1]);
 return{mean:mu,se_complex:se,cross_power:power,screen_snr:snr,calibration_phase:phase,calibration_wavelength:phase>0?4*Math.PI/phase:null,calibration_snr:Math.min(...mu.slice(11).map((z,i)=>Math.sqrt(mag(z))/se[i+11]))}}
 if(kernelOnly)return {geometry,simulate,scalar,summary,mag,mean,ok,rng};
 let results=[];
 for(let h of [1,.5]){let free=geometry(h,"free"),open=geometry(h,"open"),closed=geometry(h,"closed"),sf=scalar(free,h),so=scalar(open,h),sc=scalar(closed,h);ok(sc.slice(0,11).every(z=>mag(z)===0),"scalar closed leakage");
 for(let ext of [false,true]){let row={h,model:ext?"extended":"original",replicates:8,free:[],open:[],closed:[],seeds:[],scalar:{free:sf,open:so,closed:sc}};
 for(let i=0;i<8;i++){let seed=20261231+1000*(h===1?0:1)+i*97;row.seeds.push(seed);
 for(let[kind,g]of [["free",free],["open",open],...(i<2?[["closed",closed]]:[])]){let a=simulate(g,h,ext,seed,1),b=simulate(g,h,ext,seed,-1),d=a.map((z,j)=>[(z[0]-b[j][0])/2,(z[1]-b[j][1])/2]);row[kind].push(d);if(kind==="closed")ok(d.slice(0,11).every(z=>mag(z)===0),"Boolean closed leakage")}}
 row.free_summary=summary(row.free);row.open_summary=summary(row.open);let a=row.open_summary.mean.slice(0,11).map(mag),b=so.slice(0,11).map(mag),am=Math.max(...a),bm=Math.max(...b);row.shape_error=Math.sqrt(a.reduce((s,x,i)=>s+sq(x/am-b[i]/bm),0)/b.reduce((s,x)=>s+sq(x/bm),0));results.push(row)}}
 return {protocol:{wavelength:8,particle_speed:1,acoustic_speed:c,period:T,source:"whole-cell refresh .4 h times profile, conditional Bernoulli p=.5 +/- .15 cos",detector:"paired opposite-phase harmonic contrast /2, 11 bins x=32 y=-10:2:10, calibration x=12,14 |y|<=4",geometry:"48x32, wall x=16 +/- .8, apertures y=+/-5 +/-1.5",sampling:"6 periods, last 2 nominal periods, common random numbers across signs/models",scalar:"separate triangular leapfrog derivative forcing, reflective blocked links, sponge",screen_snr:"coherent norm / root sum complex standard errors",cross_power:"|mean|^2 - SE^2, can be negative"},results};
}
if(require.main===module)console.log(JSON.stringify(experiment(),null,2));
module.exports=experiment;
