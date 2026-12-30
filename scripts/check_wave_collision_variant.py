"""Acoustic cluster bound, asymptotic attenuation and reversible collision study."""
import argparse
import json
from pathlib import Path
import numpy as np
from fractions import Fraction as F
from check_wave_comparison import C,K,velocities,projection,acoustic,micro_one
from check_wave_comparison_exact import tables,jacobian
from check_wave_collision_variant_exact import extended_tables,jacobian_from_table

if not __debug__:
    raise SystemExit("Run without -O to keep assertions enabled")

def model_list():
    j6=np.array(jacobian(6),float)
    ext=np.array(jacobian_from_table(extended_tables()),float)
    return [(4,"square HPP",projection(4),0.),
            (6,"triangular projection",projection(6),0.),
            (6,"original",j6,5/8),
            (6,"extended",ext,-1/8)]

def attenuation_coefficient(n,beta,theta):
    v=velocities(n)@np.array([np.cos(theta),np.sin(theta)])
    return (1+beta)/(2*(1-beta))*(np.mean(v**4)-.25)

def cluster_controls():
    rows=[]
    for n,name,J,beta in model_list():
        P=projection(n); Q=np.eye(n)-P
        kinetic=float(np.linalg.norm(Q@J@Q,2)); gap=1-kinetic
        assert np.linalg.norm(J-J.T)<1e-12 and np.linalg.norm(P@J-P)<1e-12
        for fraction in (1.,.5,.25,.125):
            k=gap*fraction/8
            bound=k*(.5+kinetic/(gap-2*k))
            assert bound<.25+1e-13
            max_error=0.; min_retained_gap=10.; max_atten_error=0.
            for theta in np.linspace(0,2*np.pi,181,endpoint=False):
                v=velocities(n)@np.array([np.cos(theta),np.sin(theta)])
                U=np.exp(-1j*k*v)[:,None]*J
                eigen=np.linalg.eigvals(U)
                hyd=eigen[abs(eigen-1)<=k+1e-12]
                kin=eigen[abs(eigen-1)>k+1e-12]
                assert len(hyd)==3
                centers=np.array([-1j*C,0,1j*C]); distances=abs((hyd[:,None]-1)/k-centers)
                assert np.all(np.sum(distances<=bound+1e-12,axis=0)==1)
                assert np.all(np.sum(distances<=bound+1e-12,axis=1)==1)
                z=hyd[np.argmin(distances[:,2])]
                max_error=max(max_error,float(np.max(np.min(distances,axis=1))))
                min_retained_gap=min(min_retained_gap,float(np.min(abs(hyd[:,None]-kin))))
                coeff=attenuation_coefficient(n,beta,theta)
                max_atten_error=max(max_atten_error,abs(-np.log(abs(z))/k**2-coeff))
            rows.append(dict(n=n,model=name,k=k,kinetic_norm=kinetic,analytic_radius_bound=bound,
                             observed_max_scaled_error=max_error,observed_min_hydro_kinetic_gap=min_retained_gap,
                             max_attenuation_coefficient_error=max_atten_error))
    return rows

def spectra():
    rows=[]
    for n,name,J,beta in model_list():
        for h in (1.,.5,.25,.125,.0625):
            speeds=[]; rates=[]
            for theta in np.linspace(0,2*np.pi,121,endpoint=False):
                z,_=acoustic(n,J,K*h*np.array([np.cos(theta),np.sin(theta)]))
                speeds.append(np.angle(z)/(K*h)); rates.append(-np.log(abs(z))/h)
            rows.append(dict(n=n,model=name,h=h,phase_speed_min=float(min(speeds)),phase_speed_max=float(max(speeds)),
                relative_speed_spread=float(np.ptp(speeds)/np.mean(speeds)),attenuation_rate_min=float(min(rates)),attenuation_rate_max=float(max(rates))))
    return rows

def fillings():
    rows=[]
    for p in (F(1,10),F(1,4),F(1,2),F(3,4),F(9,10)):
        for name,t in (("original",tables(6)),("extended",extended_tables())):
            j=np.array(jacobian_from_table(t,p),float)
            # Both chirality-averaged tables are circulant; DFT diagonalizes.
            e=np.fft.fft(j[0]).real
            assert np.allclose(e[[0,1,5]],1)
            rows.append(dict(model=name,filling=float(p),quadrupole_eigenvalue=float(e[2]),alternating_eigenvalue=float(e[3])))
    return rows

def micro(reps):
    rows=[]
    # Common initial occupancies and chirality draws for matched original/extended
    # runs, same physical cells and time steps. Bootstrap intervals per model only.
    for level in range(3):
        for idx,m in enumerate(((7,0),(8,3))):
            seed=20261231+level*100+idx
            for name,t in (("original",tables(6)),("extended",extended_tables())):
                r=micro_one(6,64*2**level,m,seed,reps,collision_tables=t,
                            collision_jacobian=jacobian_from_table(t))
                r["model"]=name; rows.append(r)
                print(name,level,m,r["measured_speed"],r["measured_attenuation_rate"],flush=True)
    return rows

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--output",type=Path,required=True)
    p.add_argument("--replicates",type=int,default=16)
    args=p.parse_args()
    if args.replicates<4:p.error("at least four replicates")
    result=dict(numpy=np.__version__,cluster_controls=cluster_controls(),spectra=spectra(),fillings=fillings())
    args.output.write_text(json.dumps(result,indent=2)+"\n")
    result["microscopic"]=micro(args.replicates)
    args.output.write_text(json.dumps(result,indent=2)+"\n")
    print("PASS: spectral cluster bounds, attenuation coefficients and Boolean comparisons")

if __name__=="__main__":
    main()
