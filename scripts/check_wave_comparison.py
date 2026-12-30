"""Matched physical refinement, microscopic Boolean ensembles and scalar controls.

NumPy only. All dimensional quantities use particle speed 1 and acoustic speed
1/sqrt(2). See docs/wave-comparison.md for model/boundary distinctions.
"""
import argparse
import json
from pathlib import Path
import numpy as np
from check_wave_comparison_exact import tables, jacobian

if not __debug__:
    raise SystemExit("Run without -O to keep assertions enabled")

C = 1/np.sqrt(2)
WAVELENGTH = 8.
K = 2*np.pi/WAVELENGTH
PERIOD = WAVELENGTH/C
STEPS = {4: np.array([(1,0),(0,1),(-1,0),(0,-1)]),
         6: np.array([(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)])}

def basis(n):
    return np.eye(2) if n==4 else np.array([[1.,0.],[.5,np.sqrt(3)/2]])

def velocities(n):
    return STEPS[n] @ basis(n)

def projection(n):
    v=velocities(n)
    return (1+2*v@v.T)/n

def acoustic(n, coin, kvec):
    """Track the positive-frequency sound branch from k≈0 by eigenvector overlap."""
    v=velocities(n)
    initial=1-np.sqrt(2)*v@(kvec/np.linalg.norm(kvec))
    prev=initial/np.linalg.norm(initial)
    for fraction in np.linspace(.005,1,32):
        u=np.exp(-1j*(v@(fraction*kvec)))[:,None]*coin
        eig, vec=np.linalg.eig(u)
        overlaps=np.abs(prev.conj()@vec)
        i=int(np.argmax(overlaps))
        z=eig[i]; prev=vec[:,i]
    residual=np.linalg.norm(u@prev-z*prev)
    assert residual<1e-12 and abs(z)<=1+1e-12 and np.angle(z)>0
    return z, float(residual)

def spectra():
    rows=[]
    for n in (4,6):
        p=projection(n); j=np.array(jacobian(n),float)
        v=velocities(n)
        for h in (1.,.5,.25,.125,.0625):
            for model,coin in (("projection",p),("Bernoulli Jacobian",j),("scalar leapfrog",None)):
                speeds=[]; rates=[]; survive=[]; residuals=[]
                for theta in np.linspace(0,2*np.pi,121,endpoint=False):
                    q=K*h*np.array([np.cos(theta),np.sin(theta)])
                    if coin is None:
                        lam=(1 if n==4 else 2/3)*np.sum(2*np.sin(v@q/2)**2)
                        dt=h/2
                        omega=2/dt*np.arcsin(dt*C*np.sqrt(lam)/2/h)
                        speeds.append(omega/K); rates.append(0.); survive.append(1.)
                    else:
                        z,r=acoustic(n,coin,q)
                        speeds.append(np.angle(z)/(K*h))
                        gamma=-np.log(abs(z))/h
                        rates.append(gamma); survive.append(np.exp(-gamma*PERIOD)); residuals.append(r)
                rows.append(dict(n=n,model=model,h=h,angular_samples=121,
                    speed_min=float(min(speeds)),speed_max=float(max(speeds)),
                    speed_spread=float(np.ptp(speeds)/np.mean(speeds)),
                    max_relative_speed_error=float(np.max(abs(np.array(speeds)/C-1))),
                    attenuation_rate_min=float(min(rates)),attenuation_rate_max=float(max(rates)),
                    attenuation_per_period_min=float(min(survive)),attenuation_per_period_max=float(max(survive)),
                    largest_eigen_residual=max(residuals,default=0.)))
    for model in ("projection","Bernoulli Jacobian","scalar leapfrog"):
        for h in (.5,.25,.125):
            a,b=[next(r for r in rows if r["n"]==n and r["model"]==model and r["h"]==h) for n in (4,6)]
            # Comparison is an observation, not a pass criterion.
            assert np.isfinite(a["speed_spread"]+b["speed_spread"])
    slopes={}
    for n in (4,6):
        for model in ("projection","Bernoulli Jacobian","scalar leapfrog"):
            data=[r for r in rows if r["n"]==n and r["model"]==model and r["h"]<=.5]
            slopes[f"{n}-{model}"]=float(np.polyfit(np.log([r["h"] for r in data]),np.log([r["speed_spread"] for r in data]),1)[0])
    return dict(rows=rows, angular_spread_slopes=slopes, continuum_speed=C)

def mean_collision(f):
    """Product-Bernoulli expectation, NOT the microscopic evolution.
    Re-factorizes occupancies at each cell each step (molecular chaos).
    """
    n=len(f); out=f.copy()
    plus,minus=tables(n)
    for s in range(1<<n):
        if plus[s]==minus[s]==s: continue
        prob=np.ones_like(f[0])
        bits=np.array([(s>>i)&1 for i in range(n)])
        for i,b in enumerate(bits):
            prob*=f[i] if b else 1-f[i]
        change=np.array([((plus[s]>>i)&1)+((minus[s]>>i)&1)-2*bits[i] for i in range(n)])/2
        for i in np.flatnonzero(change):
            out[i]+=change[i]*prob
    return out

def local_checks():
    rng=np.random.default_rng(123)
    for n in (4,6):
        f=rng.uniform(0,1,(n,100))
        g=mean_collision(f)
        assert np.min(g)>=-1e-14 and np.max(g)<=1+1e-14
        m=np.vstack([np.ones(n),STEPS[n].T])
        np.testing.assert_allclose(m@g,m@f,atol=1e-13)
        eps=1e-5; eye=np.eye(n)
        num=(mean_collision(.5+eps*eye)-mean_collision(.5-eps*eye))/(2*eps)
        np.testing.assert_allclose(num,np.array(jacobian(n),float),atol=2e-10)
    return "PASS: bounded mean map, exact-moment compatibility, finite-difference Jacobian"

def micro_one(n, size, modes, seed, replicates, *, collision_tables=None, collision_jacobian=None):
    """Periodic Boolean gas, independently randomized chirality at each site/time."""
    v=velocities(n); b=basis(n); m=np.array(modes)
    q=2*np.pi/size*np.linalg.solve(b,m)
    h=np.linalg.norm(q)/K
    direction=q/np.linalg.norm(q)
    x,y=np.indices((size,size))
    phase=2*np.pi*(m[0]*x+m[1]*y)/size
    weights=np.exp(-1j*phase)
    # Traveling sound initialization; independently occupied channels.
    initial=.5+.045*(1+np.sqrt(2)*v@direction)[:,None,None]*np.cos(phase)
    rng=np.random.default_rng(seed)
    shape=(replicates,size,size)
    s=np.zeros(shape,np.uint8)
    for i in range(n):
        s |= ((rng.random(shape)<initial[i]).astype(np.uint8)<<i)
    plus,minus=np.array(tables(n) if collision_tables is None else collision_tables,np.uint8)
    pop=np.array([i.bit_count() for i in range(1<<n)],np.uint8)
    def moments(s):
        count=np.array([np.sum((s>>i)&1,axis=(1,2),dtype=np.int64) for i in range(n)])
        return np.vstack([count.sum(0), STEPS[n].T@count])
    conserved=moments(s)
    z=[]; pred=[]
    coin=np.array(jacobian(n) if collision_jacobian is None else collision_jacobian,float)
    u=np.exp(-1j*(v@q))[:,None]*coin
    p=.045*(1+np.sqrt(2)*v@direction)/2
    nt=int(np.ceil(PERIOD/h))
    for t in range(nt+1):
        z.append(np.einsum("rij,ij->r",pop[s],weights,optimize=False)/(size*size))
        pred.append(p.sum()); p=u@p
        if t==nt: break
        if n==6: g=np.where(rng.integers(0,2,shape,dtype=np.uint8),plus[s],minus[s])
        else: g=plus[s]
        s=np.zeros_like(g)
        for i,step in enumerate(STEPS[n]):
            s |= np.roll(g & (1<<i),tuple(step),axis=(1,2))
    assert np.array_equal(moments(s),conserved)
    z=np.asarray(z); pred=np.asarray(pred); times=h*np.arange(nt+1)
    keep=(times>=.2*PERIOD)&(times<=.8*PERIOD)
    def fit(w):
        phase=np.unwrap(np.angle(w))
        return np.array([-np.polyfit(times[keep],phase[keep],1)[0]/K,
                         -np.polyfit(times[keep],np.log(np.maximum(abs(w[keep]),1e-15)),1)[0]])
    mean=z.mean(1); fitted=fit(mean); expected=fit(pred)
    # Bootstrap over independent replicas, not over autocorrelated time steps.
    boots=np.array([fit(z[:,rng.integers(0,replicates,replicates)].mean(1)) for _ in range(120)])
    return dict(n=n,size=size,modes=list(modes),angle_deg=float(np.degrees(np.arctan2(*direction[::-1]))),h=float(h),
                wavelength=WAVELENGTH,replicates=replicates,seed=seed,steps=nt,
                measured_speed=float(fitted[0]),measured_attenuation_rate=float(fitted[1]),
                bootstrap_speed_95=np.quantile(boots[:,0],[.025,.975]).tolist(),
                bootstrap_attenuation_95=np.quantile(boots[:,1],[.025,.975]).tolist(),
                jacobian_fit_speed=float(expected[0]),jacobian_fit_attenuation_rate=float(expected[1]),
                relative_complex_series_error=float(np.linalg.norm(mean-pred)/np.linalg.norm(pred)),
                times=times.tolist(),mean_fourier=np.c_[mean.real,mean.imag].tolist(),
                linear_fourier=np.c_[pred.real,pred.imag].tolist(),conserved_per_replica=True)

def microscopic(replicates):
    rows=[]
    # Equal reciprocal norms within each geometry, exact physical wavelength
    # through h; square and triangle spacings differ by ~1% across geometries.
    for level in range(3):
        for n,base,modes in [(4,40,((5,0),(3,4))),(6,64,((7,0),(8,3)))]:
            for index,m in enumerate(modes):
                rows.append(micro_one(n,base*2**level,m,20261230+100*level+10*n+index,replicates))
                print("micro",n,level,m,rows[-1]["measured_speed"],flush=True)
    return rows

def lattice_grid(n,h):
    # Axial parallelogram envelops a physical rectangle; outside is strongly damped.
    b=basis(n)
    ny=int(np.ceil(32/(h*b[1,1])))+3
    nx=int(np.ceil((48+32)/(h)))+3
    i,j=np.indices((nx,ny)); y=(j-ny//2)*h*b[1,1]
    x=(i-nx//2)*h+y*b[1,0]/b[1,1]+24
    return x,y

def slit_run(n,h,model,drive,closed=False):
    """Fixed rectangular hard wall with two apertures; driven harmonic response.
    Scalar Neumann wall; gas link bounce-back. Same geometry and drive in physical units.
    """
    x,y=lattice_grid(n,h); steps=STEPS[n]
    solid=(abs(x-16)<=.8)&((abs(y-5)>1.5)&(abs(y+5)>1.5) if not closed else True)
    blocked=[np.roll(solid,tuple(-v),axis=(0,1)) for v in steps]
    edge=np.minimum.reduce([x,48-x,16-y,16+y])
    sigma=2.0*np.clip((5-edge)/5,0,1)**2
    # Smooth incident strip or fixed two-port drives just downstream of wall.
    if drive=="incident":
        source=np.exp(-((x-8)/1.1)**2)*np.exp(-(y/9)**8)
    else:
        source=np.exp(-((x-18.5)/.8)**2)*(drive[0]*np.exp(-((y-5)/1.0)**4)+drive[1]*np.exp(-((y+5)/1.0)**4))
    # Explicit zero outer guard prevents axial torus wrap (which otherwise
    # jumps physical x by a large amount through the skew y seam).
    outside=(x<0)|(x>48)|(abs(y)>16)
    outside[[0,-1],:]=True; outside[:,[0,-1]]=True
    source*=~(solid|outside)
    scalar=model=="scalar"
    dt=h/2 if scalar else h
    damping=np.exp(-sigma*dt)
    omega=2*np.pi/PERIOD
    nt=int(np.ceil(6*PERIOD/dt)); sample_start=int(np.ceil(4*PERIOD/dt))
    accum=np.zeros_like(x,dtype=complex)
    if scalar: u=np.zeros_like(x); prev=u.copy()
    else: f=np.zeros((n,*x.shape)); coin=projection(n) if model=="projection" else np.array(jacobian(n),float)
    for t in range(nt):
        tt=(t+1)*dt
        force=.006*np.cos(omega*tt)*source
        if scalar:
            lap=np.zeros_like(u)
            for v,bl in zip(steps,blocked):
                neighbor=np.roll(u,tuple(-v),axis=(0,1))
                lap+=np.where(bl,u,neighbor)-u
            # Scalar damped wave, force is derivative of gas density source.
            sf=-.006*omega*np.sin(omega*tt)*source
            new=(2*u-(1-sigma*dt/2)*prev+dt**2*(C*C*(1 if n==4 else 2/3)*lap/h**2+sf))/(1+sigma*dt/2)
            new[solid|outside]=0; prev,u=u,new; rho=u
        else:
            if model=="mean-field":
                assert np.min(f)>=-.5 and np.max(f)<=.5
                g=mean_collision(f+.5)-.5
            elif model=="fractional":
                d=(np.minimum(f[1],f[3])-np.minimum(f[0],f[2]))/2
                g=f+np.stack([d,-d,d,-d])
            else:
                g=(coin@f.reshape(n,-1)).reshape(f.shape)
            dest=np.zeros_like(g)
            for i,(v,bl) in enumerate(zip(steps,blocked)):
                dest[(i+n//2)%n]+=g[i]*bl
                dest[i]+=np.roll(g[i]*(~bl),tuple(v),axis=(0,1))
            f=dest*damping+dt*force/n
            f[:,solid|outside]=0; rho=f.sum(0)
        if t>=sample_start: accum+=rho*np.exp(1j*omega*tt)*2/(nt-sample_start)
    # Interpolate onto common physical detector x=32, y=-10..10.
    ys=y[0]; screen=np.array([np.interp(32,x[:,j],accum[:,j].real)+1j*np.interp(32,x[:,j],accum[:,j].imag) for j in range(x.shape[1])])
    target=np.linspace(-10,10,81)
    return np.interp(target,ys,screen.real)+1j*np.interp(target,ys,screen.imag)

def comparison_slits():
    rows=[]; profiles={}
    for h in (1.,.5,.25):
        for n,models in [(4,("projection","mean-field","fractional","scalar")),(6,("projection","Jacobian","mean-field","scalar"))]:
            for model in models:
                a=slit_run(n,h,model,"incident")
                closed=slit_run(n,h,model,"incident",True)
                amp=abs(a); I=amp**2
                # Normalized profile vs scalar; retain absolute detector scale.
                assert I.max()>1e-15 and np.isfinite(I).all()
                assert np.max(abs(closed))/amp.max()<1e-6, "closed-wall leakage"
                row=dict(n=n,h=h,model=model,peak=float(I.max()),visibility=float(np.ptp(I)/(I.max()+I.min())),
                         closed_to_open_peak_amplitude_ratio=float(np.max(abs(closed))/amp.max()),
                         normalized_intensity=(I/I.max()).tolist())
                rows.append(row); profiles[n,h,model]=I/I.max()
                print("slits",n,h,model,row["closed_to_open_peak_amplitude_ratio"],flush=True)
    def distance(a,b): return float(np.linalg.norm(a-b)/np.linalg.norm(b))
    # Compare both with finest triangular scalar and same-grid scalar.
    ref=profiles[6,.25,"scalar"]
    for r in rows:
        n,h,m=r["n"],r["h"],r["model"]
        a=profiles[n,h,m]
        r["relative_shape_error_to_same_grid_scalar"]=distance(a,profiles[n,h,"scalar"])
        r["relative_shape_error_to_finest_triangular_scalar"]=distance(a,ref)
        if h<1: r["relative_shape_change_from_coarser"]=distance(a,profiles[n,2*h,m])
    # Same boundary geometry; source superposition is meaningful here.
    controls=[]
    for n,m in [(4,"projection"),(6,"projection"),(6,"mean-field"),(6,"scalar")]:
        h=.5
        l=slit_run(n,h,m,(1,0)); r=slit_run(n,h,m,(0,1))
        plus=slit_run(n,h,m,(1,1)); minus=slit_run(n,h,m,(1,-1))
        err=max(np.linalg.norm(plus-l-r),np.linalg.norm(minus-l+r))/np.linalg.norm(plus)
        if m!="mean-field": assert err<1e-10
        controls.append(dict(n=n,model=m,h=h,relative_superposition_residual=float(err),
                             center_in_phase=float(abs(plus[40])**2),center_antiphase=float(abs(minus[40])**2)))
    return dict(screen_y=np.linspace(-10,10,81).tolist(),rows=rows,fixed_geometry_phase_controls=controls)

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--output",type=Path,required=True)
    ap.add_argument("--replicates",type=int,default=12)
    ap.add_argument("--skip-slits",action="store_true")
    args=ap.parse_args()
    if args.replicates<4: ap.error("at least 4 replicates")
    result=dict(numpy=np.__version__,wavelength=WAVELENGTH,acoustic_period=PERIOD,
                local_checks=local_checks(),spectra=spectra(),microscopic=microscopic(args.replicates))
    args.output.write_text(json.dumps(result,indent=2)+"\n")
    if not args.skip_slits:
        result["slits"]=comparison_slits()
        args.output.write_text(json.dumps(result,indent=2)+"\n")
    print("PASS: matched refinement numerical controls")

if __name__=="__main__":
    main()
