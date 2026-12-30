"""Second lattice-wave checkpoint. NumPy required, deterministic finite controls.
Usage: python scripts/check_wave_geometry.py --output docs/wave-geometry-results.json
       (optional --plot /tmp/wave-geometry.png; matplotlib required only for plot)
"""
import argparse
import itertools
import json
from pathlib import Path

if not __debug__:
    raise SystemExit("Run without -O to keep assertions enabled")

import numpy as np
from check_wave_geometry_exact import hex_collision

SQUARE = np.array([(1,0),(0,1),(-1,0),(0,-1)], dtype=int)
TRIANGLE = np.array([(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)], dtype=int)

def physical(steps):
    """Axial basis for a triangular lattice, Cartesian for a square lattice."""
    basis = np.array([[1.,0.],[.5,np.sqrt(3)/2]]) if len(steps)==6 else np.eye(2)
    return steps @ basis

def projection(steps):
    v=physical(steps)
    m=np.vstack([np.ones(len(v)),v.T])
    p=m.T @ np.diag([1/len(v),2/len(v),2/len(v)]) @ m
    np.testing.assert_allclose(p@p,p,atol=1e-14)
    np.testing.assert_allclose(m@p,m,atol=1e-14)
    return v,m,p

def fhp_state(state, chirality):
    """Explicit FHP-inspired six-velocity collision: pair, hole-pair and triple.
    Chirality +1 or -1 is prescribed independently of the state. No rest particle.
    """
    assert chirality in (-1,1)
    p=set(i for i in range(6) if state & (1<<i))
    if len(p)==2 and any((i+3)%6 in p for i in p):
        p={(i+chirality)%6 for i in p}
    elif len(p)==4:
        holes=set(range(6))-p
        if any((i+3)%6 in holes for i in holes):
            p=set(range(6))-{(i+chirality)%6 for i in holes}
    elif p in ({0,2,4},{1,3,5}):
        p=set(range(6))-p
    return sum(1<<i for i in p)

def state_moments(state):
    p=np.array([(state>>i)&1 for i in range(6)],dtype=int)
    return (int(p.sum()),*map(int,p@TRIANGLE))

def stream(f,steps,inverse=False):
    return np.stack([np.roll(g,tuple((-v if inverse else v)),axis=(0,1))
                     for g,v in zip(f,steps)])

def boolean_controls():
    tables={s:np.array([fhp_state(i,s) for i in range(64)],dtype=np.uint8) for s in (-1,1)}
    for s,t in tables.items():
        assert sorted(t.tolist())==list(range(64))
        for i,z in enumerate(t):
            assert state_moments(i)==state_moments(int(z))
            assert int(z)==hex_collision(i,s==1)
            assert tables[-s][z]==i
    rng=np.random.default_rng(20261230)
    f=rng.integers(0,2,(6,31,37),dtype=np.uint8)
    f0=f.copy()
    weights=(1<<np.arange(6))[:,None,None]
    def collision(f,t):
        states=(f*weights).sum(0).astype(np.uint8)
        return ((t[states][None,:,:] >> np.arange(6)[:,None,None]) & 1).astype(np.uint8)
    def moments(f):
        totals=f.reshape(6,-1).sum(1,dtype=np.int64)
        return np.r_[totals.sum(), totals@TRIANGLE]
    totals0=moments(f); steps=120
    for t in range(steps):
        f=stream(collision(f,tables[(-1)**t]),TRIANGLE)
        assert np.array_equal(moments(f),totals0)
    for t in reversed(range(steps)):
        f=collision(stream(f,TRIANGLE,True),tables[-((-1)**t)])
    assert np.array_equal(f,f0)
    return {"local_states_per_chirality":64,"chiralities":2,"periodic_steps":steps,
            "global_exact_recovery":True,"mass_momentum":totals0.tolist()}

def exact_moments():
    # Scaled physical triangle coordinates: (2 x component, 2/sqrt(3) y component).
    scaled=[(2,0),(1,1),(-1,1),(-2,0),(-1,-1),(1,-1)]
    cases=0
    for x,y in itertools.product(range(-5,6),repeat=2):
        dots=[a*x+b*y for a,b in scaled]
        assert sum(z*z for z in dots)==4*(3*x*x+y*y)
        assert sum(z**4 for z in dots)==4*(3*x*x+y*y)**2
        # Independent coefficient check of square 4th moment.
        assert sum((a*x+b*y)**4 for a,b in SQUARE)==2*(x**4+y**4)
        cases+=1
    return {"scaled_integer_moment_cases":cases,
            "triangle_scaled_second":"4*(3*x^2+y^2)",
            "triangle_scaled_fourth":"4*(3*x^2+y^2)^2",
            "physical_triangle_fourth":"(9/4)*(kx^2+ky^2)^2",
            "physical_square_fourth":"2*(kx^4+ky^4)"}

def spectral():
    angles=np.linspace(0,2*np.pi,361,endpoint=False)
    rows=[]
    c=1/np.sqrt(2); dt=.5
    for name,steps in [("square",SQUARE),("triangle",TRIANGLE)]:
        v,m,p=projection(steps)
        for k in [.025,.05,.1,.2,.4,.8,1.2,1.4]:
            speeds=[]; moduli=[]; scalar=[]; residuals=[]
            for theta in angles:
                wave=k*np.array([np.cos(theta),np.sin(theta)])
                phase=np.exp(-1j*(v @ wave))
                u=phase[:,None]*p
                eig,vec=np.linalg.eig(u)
                i=max([ix for ix,z in enumerate(eig) if abs(z)>1e-8],key=lambda ix:np.angle(eig[ix]))
                z=eig[i]
                speeds.append(np.angle(z)/k); moduli.append(abs(z))
                residuals.append(np.linalg.norm(u@vec[:,i]-z*vec[:,i]))
                # Standard nearest-neighbor scalar wave reference; matched long-wave c.
                lam=(1 if len(v)==4 else 2/3)*np.sum(2*np.sin(v@wave/2)**2)
                omega=2/dt*np.arcsin(dt*c*np.sqrt(lam)/2)
                scalar.append(omega/k)
            rows.append({"lattice":name,"k":k,"angles":len(angles),
                         "phase_speed_min":float(min(speeds)),"phase_speed_max":float(max(speeds)),
                         "relative_speed_spread":float(np.ptp(speeds)/np.mean(speeds)),
                         "modulus_min":float(min(moduli)),"modulus_max":float(max(moduli)),
                         "modulus_spread":float(np.ptp(moduli)),
                         "scalar_relative_speed_spread":float(np.ptp(scalar)/np.mean(scalar)),
                         "max_eigenpair_residual":float(max(residuals))})
    by={(r["lattice"],r["k"]):r for r in rows}
    for name in ("square","triangle"):
        r=by[name,.025]
        assert max(abs(r["phase_speed_min"]-c),abs(r["phase_speed_max"]-c))<1e-4
    for k in [.05,.1,.2,.4]:
        a,b=by["square",k],by["triangle",k]
        assert b["relative_speed_spread"]<a["relative_speed_spread"]
        assert b["modulus_spread"]<a["modulus_spread"]
        assert b["scalar_relative_speed_spread"]<a["scalar_relative_speed_spread"]
    assert max(r["max_eigenpair_residual"] for r in rows)<1e-12
    slopes={}
    ks=np.array([.05,.1,.2,.4])
    for name in ("square","triangle"):
        for metric in ("relative_speed_spread","modulus_spread","scalar_relative_speed_spread"):
            ys=np.array([by[name,k][metric] for k in ks])
            slopes[f"{name}_{metric}"]=float(np.polyfit(np.log(ks),np.log(ys),1)[0])
    return {"rows":rows,"small_k_log_log_slopes":slopes}

def unitary_controls():
    rng=np.random.default_rng(271828)
    rows=[]
    for name,steps in [("square",SQUARE),("triangle",TRIANGLE)]:
        v,m,p=projection(steps); eye=np.eye(len(v)); q=eye-p
        x=rng.normal(size=len(v))+1j*rng.normal(size=len(v))
        probe=np.zeros(len(v)); probe[0]=1
        for a in [0.,.5,1.,-1.,1j,np.exp(.7j)]:
            coin=p+a*q
            loss=np.vdot(x,x).real-np.vdot(coin@x,coin@x).real
            expected=(1-abs(a)**2)*np.vdot(q@x,q@x).real
            assert abs(loss-expected)<1e-12
            assert np.max(abs(m@coin-m))<1e-14
            unitary_error=np.linalg.norm(coin.conj().T@coin-eye)
            if abs(abs(a)-1)<1e-14:
                assert unitary_error<1e-13
            else:
                assert unitary_error>0.1
            rows.append({"lattice":name,"alpha":[float(np.real(a)),float(np.imag(a))],
                         "unitarity_frobenius_error":float(unitary_error),
                         "loss_identity_error":float(abs(loss-expected))})
        coin=p+np.exp(.7j)*q
        f=rng.normal(size=(len(v),31,37))+1j*rng.normal(size=(len(v),31,37))
        f0=f.copy(); n0=np.vdot(f,f).real; drift=0.
        for _ in range(200):
            f=stream(np.einsum("ij,jxy->ixy",coin,f),steps)
            drift=max(drift,abs(np.vdot(f,f).real/n0-1))
        for _ in range(200):
            f=np.einsum("ij,jxy->ixy",coin.conj().T,stream(f,steps,True))
        reverse=float(np.linalg.norm(f-f0)/np.linalg.norm(f0))
        assert drift<1e-12 and reverse<1e-12
        # Real reflection, preserving moments and amplitudes, has negative entries.
        negative=float(np.min((2*p-eye)@probe))
        assert negative<0
        # Fourier symbols are unitary for every wavevector.
        eigenmod=[]
        for theta in np.linspace(0,2*np.pi,181):
            wave=1.2*np.array([np.cos(theta),np.sin(theta)])
            z=np.linalg.eigvals(np.exp(-1j*v@wave)[:,None]*coin)
            eigenmod.extend(abs(z))
        spectrum_error=float(max(abs(np.array(eigenmod)-1)))
        assert spectrum_error<1e-12
        rows.append({"lattice":name,"walk_steps":200,"maximum_relative_norm_drift":float(drift),
                     "inverse_relative_l2_error":reverse,
                     "reflection_minimum_output_from_one_positive_channel":negative,
                     "max_symbol_eigenvalue_modulus_error":spectrum_error})
    # 50/50 quantum beam splitter vs 50/50 probability mixer.
    b=np.array([[1,1j],[1j,1]])/np.sqrt(2)
    markov=abs(b)**2
    incoming=np.array([1.,0.])
    phase_rows=[]
    for deg in range(0,361,15):
        theta=np.deg2rad(deg)
        out=b@np.diag([1,np.exp(1j*theta)])@b@incoming
        observed=abs(out)**2
        expected=np.array([np.sin(theta/2)**2,np.cos(theta/2)**2])
        statistical=markov@markov@incoming
        np.testing.assert_allclose(observed,expected,atol=1e-14)
        np.testing.assert_allclose(statistical,[.5,.5],atol=1e-14)
        phase_rows.append({"phase_deg":deg,"coherent_port_0":float(observed[0]),
                           "coherent_port_1":float(observed[1]),"incoherent_port_0":float(statistical[0])})
    return {"collision_and_walk":rows,"two_path_phase_control":phase_rows}

def maxwell_control():
    # 2D periodic Yee-like TMz, dimensionless vacuum c=eps=mu=1, dx=dy=1.
    # E integer times, H half-integer times. Forward/backward staggered
    # differences are negative adjoints on the periodic torus.
    def plus(x,axis): return np.roll(x,-1,axis=axis)-x
    def minus(x,axis): return x-np.roll(x,1,axis=axis)
    n=64; dt=.5
    X,Y=np.indices((n,n)); e=np.exp(-((X-n//2)**2+(Y-n//2)**2)/40.)
    hx=np.zeros_like(e); hy=np.zeros_like(e)
    energy0=None; drift=0.; divmax=0.
    for _ in range(240):
        nx=hx-dt*plus(e,1); ny=hy+dt*plus(e,0)
        energy=float(np.sum(e*e+hx*nx+hy*ny))
        if energy0 is None: energy0=energy
        drift=max(drift,abs(energy/energy0-1))
        divmax=max(divmax,float(np.max(abs(plus(nx,0)+plus(ny,1)))))
        e=e+dt*(minus(ny,0)-minus(nx,1)); hx,hy=nx,ny
    assert drift<1e-12 and divmax<1e-12
    return {"grid":n,"steps":240,"dt_over_dx":dt,"modified_staggered_energy":energy0,
            "maximum_relative_energy_drift":drift,"maximum_magnetic_divergence":divmax,
            "field_components":["E_z","H_x","H_y"]}

def main():
    args=argparse.ArgumentParser(description=__doc__)
    args.add_argument("--output",type=Path); args.add_argument("--plot",type=Path)
    arg=args.parse_args()
    report={"numpy_version":np.__version__,"boolean":boolean_controls(),"exact_moments":exact_moments(),
            "spectral":spectral(),"unitary":unitary_controls(),"maxwell":maxwell_control()}
    if arg.output: arg.output.write_text(json.dumps(report,indent=2)+"\n")
    if arg.plot:
        import matplotlib
        matplotlib.use("Agg")
        import matplotlib.pyplot as plt
        fig,ax=plt.subplots(1,3,figsize=(13,4),layout="constrained")
        for name in ["square","triangle"]:
            rows=[r for r in report["spectral"]["rows"] if r["lattice"]==name]
            ax[0].loglog([r["k"] for r in rows],[r["relative_speed_spread"] for r in rows],"o-",label=name)
            ax[1].loglog([r["k"] for r in rows],[r["modulus_spread"] for r in rows],"o-",label=name)
        ax[0].set(xlabel="Lattice wave number",ylabel="Relative phase-speed spread")
        ax[1].set(xlabel="Lattice wave number",ylabel="Eigenvalue modulus spread")
        for a in ax[:2]: a.legend(); a.grid(alpha=.2)
        rows=report["unitary"]["two_path_phase_control"]
        for key,label in [("coherent_port_0","Coherent"),("incoherent_port_0","Probability mixer")]:
            ax[2].plot([r["phase_deg"] for r in rows],[r[key] for r in rows],label=label)
        ax[2].set(xlabel="Relative path phase (degrees)",ylabel="Port 0 probability in benchmark")
        ax[2].legend()
        fig.savefig(arg.plot,dpi=150); plt.close(fig)
    print(json.dumps({"boolean":report["boolean"],"spectral_slopes":report["spectral"]["small_k_log_log_slopes"],"maxwell":report["maxwell"]},indent=2))
    print("PASS: six-channel Boolean, angular moments/spectra, amplitude norm/reversal, coherent phase and Maxwell controls")

if __name__=="__main__":
    main()
