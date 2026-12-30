"""Finite and numerical controls for lattice wave emergence; requires NumPy.
The integer, Boolean, and linear closures are explicitly distinct models.
Run python scripts/check_lattice_wave.py [--output results.json] [--plot plot.png].
"""
import argparse
import itertools
import json
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("Refusing optimized Python: assertions are checks")

import numpy as np

VELOCITIES = [(1,0),(-1,0),(0,1),(0,-1)]
Q = np.array([1.,1.,-1.,-1.])
C = np.eye(4) - np.outer(Q,Q)/4

def moments(f):
    totals = f.reshape(4,-1).sum(1)
    return np.array([totals.sum(), totals[0]-totals[1], totals[2]-totals[3]])

def collide_int(f):
    e,w,n,s = f
    d = np.minimum(n,s)//2 - np.minimum(e,w)//2
    return f + np.stack([d,d,-d,-d])

def collide_fractional(f):
    e,w,n,s = f
    d = (np.minimum(n,s)-np.minimum(e,w))/2
    return f + np.stack([d,d,-d,-d])

def collide_hpp(f):
    e,w,n,s = f.astype(bool)
    h = e & w & ~n & ~s
    v = n & s & ~e & ~w
    d = v.astype(int)-h.astype(int)
    return f + np.stack([d,d,-d,-d])

def collide_linear(f):
    d = -(f[0]+f[1]-f[2]-f[3])/4
    return f + np.stack([d,d,-d,-d])

def stream(f):
    return np.stack([np.roll(g, v, axis=(0,1)) for g,v in zip(f,VELOCITIES)])

def finite_controls():
    for z in itertools.product(range(2), repeat=4):
        p=np.array(z)
        r=collide_hpp(p)
        assert np.all((r==0)|(r==1))
        assert np.array_equal(moments(r), moments(p))
        assert np.array_equal(collide_hpp(r), p)
    fractional = 0
    for z in itertools.product(range(6), repeat=4):
        p=np.array(z)
        r=collide_int(p)
        assert np.min(r)>=0 and np.array_equal(moments(r),moments(p))
        r=collide_fractional(p)
        assert np.min(r)>=0 and np.array_equal(moments(r),moments(p))
        assert np.array_equal(collide_fractional(r),r)
        fractional += 1
    rng=np.random.default_rng(20261229)
    for collision, maxval in [(collide_int,1000),(collide_hpp,2)]:
        f=rng.integers(0,maxval,(4,29,31))
        before=moments(f)
        for _ in range(80):
            f=stream(collision(f))
            assert np.array_equal(moments(f),before)
    assert np.max(np.abs(C@C-C))==0
    assert np.array_equal(C@Q,np.zeros(4))
    assert np.array_equal(C@np.ones(4),np.ones(4))
    # A two-real-coordinate rotation is not the same operation as mixing.
    m=np.array([[.5,.5],[.5,.5]])
    u=np.array([[0.,-1.],[1.,0.]])
    x=np.array([1.,-1.])
    assert np.linalg.norm(m@x)==0 and np.linalg.norm(u@x)==np.linalg.norm(x)
    # The actual pair rule is not additive even about a uniform background.
    e=np.array([1.,0.,0.,0.]); w=np.array([0.,1.,0.,0.])
    assert not np.array_equal(collide_fractional(e+w),collide_fractional(e)+collide_fractional(w))
    # 100 random signed states: exact projection norm loss by algebra.
    p=rng.normal(size=(4,100))
    r=collide_linear(p)
    np.testing.assert_allclose(np.sum(p*p-r*r,axis=0), (Q@p)**2/4,atol=1e-12)
    return {"hpp_local_cases":16,"integer_and_fractional_local_cases_each":fractional,
            "periodic_steps_each":80,"linear_loss_random_cases":100,
            "pair_mix_difference_mode":[0,0],"rotation_difference_mode":[1,1],
            "singular_values_projection":np.linalg.svd(C,compute_uv=False).tolist()}

def dispersion():
    results=[]
    for k in [.025,.1,.3,.6,1.0,1.4]:
        for deg in [0,22.5,45]:
            th=np.deg2rad(deg)
            phase=np.exp(-1j*np.asarray(VELOCITIES)@np.array([k*np.cos(th),k*np.sin(th)]))
            U=phase[:,None]*C
            eig=np.linalg.eigvals(U)
            # Reject spurious phase from the exact zero eigenvalue.
            sound=max((z for z in eig if abs(z)>1e-8),key=np.angle)
            results.append({"k":k,"angle_deg":deg,"phase_speed":float(np.angle(sound)/k),
                            "modulus":float(abs(sound)),
                            "eigen_residual":float(abs(np.linalg.det(U-sound*np.eye(4))))})
    assert max(abs(r["phase_speed"]-1/np.sqrt(2)) for r in results[:3])<1e-4
    assert all(r["modulus"] <= 1+1e-12 and r["eigen_residual"]<1e-12 for r in results)
    return results

def pulse():
    # Real, positive background; a small smooth radial density excess.
    N=160
    xx,yy=np.indices((N,N)); r2=(xx-N//2)**2+(yy-N//2)**2
    bump=50*np.exp(-r2/(2*5**2))
    f=np.broadcast_to(1000+bump/4,(4,N,N)).copy()
    initial=moments(f)
    g=f.copy()
    for _ in range(60):
        f=stream(collide_fractional(f))
        g=stream(collide_linear(g))
    assert np.min(f)>=0
    conserved_error=float(np.max(np.abs(moments(f)-initial)))
    assert conserved_error<1e-5
    a=f.sum(0)-4000; b=g.sum(0)-4000
    # L2 *shape* discrepancy, not a continuum convergence proof.
    rel=float(np.linalg.norm(a-b)/np.linalg.norm(a))
    return {"grid":N,"steps":60,"background_per_direction":1000,
            "physical_pair_mass_momentum_abs_error":conserved_error,
            "fractional_vs_linear_relative_l2":rel},a,b

def wall_run(openings,collision=collide_linear,aperture_drive=None):
    # Signed perturbation closure, absorbing outer sponge; rigid reflecting screen.
    # Separate apertures are different boundary operators, not a superposition test.
    nx,ny=160,160
    X,Y=np.indices((nx,ny))
    wall=64; screen=112; centers=(58,102); width=5
    solid=X==wall
    for i in openings:
        solid &= ~((X==wall)&(abs(Y-centers[i])<=width//2))
    edges=np.minimum.reduce([X,nx-1-X,Y,ny-1-Y])
    sponge=np.minimum(1.,edges/18.)**.6 * .996
    if aperture_drive is None:
        source=(X==25)*np.exp(-((Y-80)/45)**8)
    else:
        # Coherent sources just outside the open apertures; keep wall geometry
        # fixed while changing relative drive phase or turning off a source.
        source=sum(weight*((X==wall+1)&(abs(Y-center)<=width//2))
                   for weight,center in zip(aperture_drive,centers))
    f=np.zeros((4,nx,ny))
    blocked=[np.roll(solid,(-vx,-vy),axis=(0,1)) for vx,vy in VELOCITIES]
    z=np.zeros((nx,ny),complex)
    omega=2*np.pi/24
    steps=720; samples=240; max_disturbance=0.
    for t in range(steps):
        g=collision(f)
        dest=np.zeros_like(g)
        for i,v in enumerate(VELOCITIES):
            # Reflect into the opposite channel at the starting cell.
            dest[i^1] += g[i]*blocked[i]
            dest[i] += np.roll(g[i]*(~blocked[i]),v,axis=(0,1))
        f=dest*sponge
        f[:,solid]=0
        f+=np.cos(omega*(t+1))*source/4
        max_disturbance=max(max_disturbance,float(np.max(abs(f))))
        if t>=steps-samples:
            z+=f.sum(0)*np.exp(1j*omega*(t+1))*2/samples
    assert max_disturbance < 1000 # adding uniform background keeps physical populations nonnegative
    return z,screen,centers

def experiment():
    controls=finite_controls()
    dispers=dispersion()
    pul,a,b=pulse()
    both,screen,centers=wall_run([0,1])
    left,_,_=wall_run([0])
    right,_,_=wall_run([1])
    closed,_,_=wall_run([])
    # Difference from a uniform positive background B=1000. For fractional
    # pairMix, adding B to all channels cancels in the pair difference exactly.
    # wall_run checks the disturbance bound at every step.
    pair,_,_=wall_run([0,1],collide_fractional)
    pair_closed,_,_=wall_run([],collide_fractional)
    assert np.max(abs(pair_closed[screen]))<1e-12
    I=abs(both[screen])**2
    baseline=abs(left[screen])**2+abs(right[screen])**2
    Y=np.arange(len(I))
    roi=abs(Y-80)<=45
    # symmetry and closed screen are decisive negative controls.
    assert np.max(abs(closed[screen]))<1e-12
    # even grid, source and openings centered at y=80 with absorbing edge slight asymmetry
    contrast=float((I[roi].max()-I[roi].min())/(I[roi].max()+I[roi].min()))
    assert contrast>.5 and I[roi].max()>1e-8
    # Find interior local maxima/minima within detector ROI.
    maxima=[int(y) for y in Y[1:-1] if roi[y] and I[y]>I[y-1] and I[y]>I[y+1]]
    minima=[int(y) for y in Y[1:-1] if roi[y] and I[y]<I[y-1] and I[y]<I[y+1]]
    assert len(maxima)>=2 and len(minima)>=2
    Ip=abs(pair[screen])**2
    pmax=[int(y) for y in Y[1:-1] if roi[y] and Ip[y]>Ip[y-1] and Ip[y]>Ip[y+1]]
    pmin=[int(y) for y in Y[1:-1] if roi[y] and Ip[y]<Ip[y-1] and Ip[y]<Ip[y+1]]
    pvis=float(np.ptp(Ip[roi])/(Ip[roi].max()+Ip[roi].min()))
    zl,_,_=wall_run([0,1],aperture_drive=(1,0))
    zr,_,_=wall_run([0,1],aperture_drive=(0,1))
    zp,_,_=wall_run([0,1],aperture_drive=(1,1))
    zm,_,_=wall_run([0,1],aperture_drive=(1,-1))
    err=float(max(np.max(abs(zp-zl-zr)),np.max(abs(zm-zl+zr))))
    assert err<1e-11
    center_plus=float(abs(zp[screen,80])**2)
    center_minus=float(abs(zm[screen,80])**2)
    assert center_plus>10*center_minus
    pp,_,_=wall_run([0,1],collide_fractional,aperture_drive=(1,1))
    pm,_,_=wall_run([0,1],collide_fractional,aperture_drive=(1,-1))
    report={"parameters":{"source_period_steps":24,"wall_x":64,"screen_x":screen,
             "slit_centers_y":list(centers),"slit_width_cells":5,"steps":720,
             "demodulation_steps":240,"uniform_damping":.996,"roi_y":[35,125]},
            "finite_controls":controls,"dispersion":dispers,"pulse":pul,
            "fixed_geometry_phase_control":{"linear_superposition_max_abs_error":err,
                "linear_center_in_phase":center_plus,"linear_center_antiphase":center_minus,
                "fractional_center_in_phase":float(abs(pp[screen,80])**2),
                "fractional_center_antiphase":float(abs(pm[screen,80])**2),
                "description":"Sources immediately beyond both open slits, not a plane incident wave. Only source weights change."},
            "fractional_pair_slits":{"visibility":pvis,"local_maxima_y":pmax,"local_minima_y":pmin,
                "screen_peak_intensity_proxy":float(Ip.max()),"closed_screen_max_amplitude":float(np.max(abs(pair_closed[screen]))),
                "intensity_proxy":Ip.tolist(),"relative_screen_l2_difference":float(np.linalg.norm(Ip-I)/np.linalg.norm(I))},
            "double_slit":{"visibility":contrast,"local_maxima_y":maxima,"local_minima_y":minima,
                "closed_screen_max_amplitude":float(np.max(abs(closed[screen]))),
                "screen_peak_intensity_proxy":float(I.max()),
                "intensity_proxy":I.tolist(),"separate_aperture_intensity_sum":baseline.tolist(),
                "caveat":"Squared harmonic density amplitude, not measured optical brightness or quantum probability. Separate apertures change the boundary operator."}}
    return report,(a,b,both,I,baseline,Ip)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output",type=Path)
    parser.add_argument("--plot",type=Path)
    args=parser.parse_args()
    report,data=experiment()
    if args.output:
        args.output.write_text(json.dumps(report,indent=2)+"\n")
    if args.plot:
        import matplotlib
        matplotlib.use("Agg")
        import matplotlib.pyplot as plt
        a,b,z,I,baseline,Ip=data
        fig,ax=plt.subplots(2,2,figsize=(10,8),layout="constrained")
        lim=max(np.max(abs(a)),np.max(abs(b)))
        for j,m in enumerate([a,b]):
            ax[0,j].imshow(m.T,origin="lower",cmap="RdBu_r",vmin=-lim,vmax=lim)
            ax[0,j].set_title(["Fractional eligible-pair gas","Linear projection control"][j])
        ax[1,0].imshow(abs(z.T)**2,origin="lower",cmap="magma",vmax=np.quantile(abs(z)**2,.98))
        ax[1,0].axvline(112,color="cyan",ls="--",lw=1)
        ax[1,0].set_title("Two-slit harmonic density intensity proxy")
        ax[1,1].plot(I,label="Linear closure: two slits")
        ax[1,1].plot(Ip,label="Eligible pair rule: two slits")
        ax[1,1].plot(baseline,label="Sum of separate-slit intensities",ls="--")
        ax[1,1].set(xlim=(35,125),xlabel="Screen y (cells)",ylabel="Squared amplitude")
        ax[1,1].legend(fontsize=8)
        fig.savefig(args.plot,dpi=150)
        plt.close(fig)
    print(json.dumps({k:v for k,v in report.items() if k not in ("double_slit","fractional_pair_slits")},indent=2))
    print(json.dumps({k:v for k,v in report["double_slit"].items() if not isinstance(v,list) or k.endswith("_y")},indent=2))
    print(json.dumps({k:v for k,v in report["fractional_pair_slits"].items() if k!="intensity_proxy"},indent=2))
    print("PASS: finite conservation, loss, dispersion and slit controls")

if __name__=="__main__":
    main()
