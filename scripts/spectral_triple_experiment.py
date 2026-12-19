"""Bounded CCM v1 numerical replication, arithmetic input from prime powers.

Optional dependency: mpmath==1.3.0. Construction never queries zeta zeros.
Usage: python3 spectral_triple_experiment.py construct spectra.json
Then:  python3 spectral_triple_experiment.py evaluate spectra.json evaluation.json
"""
import argparse
import hashlib
import json
import platform
import time
from pathlib import Path

from check_spectral_triple import divided_difference, perturbation

if not __debug__:
    raise SystemExit("Run without -O to keep assertions enabled")

X_GRID = (10, 30, 100)
N_GRID = (8, 16, 24)
PRECISIONS = (30, 60)
HIGH_PRECISIONS = (120, 180)
NODE_COUNTS = {30: 160, 60: 256, 120: 384, 180: 512}
VARIANTS = ("full", "no_primes", "primes_only")
SOURCE = "https://arxiv.org/html/2511.22755v1"
ARGUMENTS = (("0.37", "0.2"), ("1.23", "0"), ("3.17", "-0.4"))


def prime_powers(X):
    primes = []
    for p in range(2, X+1):
        if all(p % q for q in primes if q*q <= p):
            primes.append(p)
    powers = []
    for p in primes:
        k, exponent = p, 1
        while k <= X:
            powers.append((k,p,exponent))
            k *= p
            exponent += 1
    return sorted(powers)


def maxabs(mp, A):
    return max((abs(x) for x in A), default=mp.mpf(0))


def normscale(mp, A):
    return max(mp.mpf(1), maxabs(mp,A))


def q(mp, L, i, j, x):
    """CCM (2.9)-(2.10), with stable off-diagonal difference."""
    if i == j:
        return 2*(1-x/L)*mp.cos(2*mp.pi*i*x/L)
    return -2*mp.cos(mp.pi*(i+j)*x/L)*mp.sin(mp.pi*(i-j)*x/L)/(mp.pi*(i-j))


def pole(mp,L,i,j):
    return (32*L*mp.sinh(L/4)**2*(L**2-16*mp.pi**2*i*j) /
            ((L**2+16*mp.pi**2*i*i)*(L**2+16*mp.pi**2*j*j)))


def arch_integrand(mp,L,i,j,x):
    if x == 0:
        return mp.mpf("0.5")-1/L if i == j else -1/L
    if i == j:
        # q(x)-q(0) uses cos(theta)-1 = -2 sin(theta/2)^2.
        u = x/L
        qm = -4*(1-u)*mp.sin(mp.pi*i*u)**2-2*u
        numerator = 2*mp.expm1(x/2)+mp.exp(x/2)*qm
    else:
        numerator = mp.exp(x/2)*q(mp,L,i,j,x)
    return numerator/(2*mp.sinh(x))


def arch_const(mp,L):
    return mp.euler+mp.log(4*mp.pi*mp.tanh(L/2))


def build_basis(mp,X, nodes, weights):
    """Precompute a,b up to max N; directly check a fixed entry subset."""
    L = mp.log(X)
    powers = [(mp.log(k),mp.log(p)/mp.sqrt(k),e) for k,p,e in prime_powers(X)]
    nmax = max(N_GRID)
    # Gauss-Legendre nodes mapped from [-1,1] to [0,L].
    samples = [(L*(1+x)/2,L*w/2) for x,w in zip(nodes,weights)]
    a = {v:{} for v in VARIANTS}
    b = {v:{} for v in VARIANTS}
    for i in range(nmax+1):
        ad = pole(mp,L,i,i)-arch_const(mp,L)-mp.fsum(
            w*arch_integrand(mp,L,i,i,x) for x,w in samples)
        bd = i*(pole(mp,L,i,0)-mp.fsum(
            w*arch_integrand(mp,L,i,0,x) for x,w in samples)) if i else mp.mpf(0)
        for v in VARIANTS:
            allowed = [(x,w) for x,w,e in powers
                       if v=="full" or (v=="primes_only" and e==1)]
            a[v][i] = ad-mp.fsum(w*q(mp,L,i,i,x) for x,w in allowed)
            b[v][i] = bd-i*mp.fsum(w*q(mp,L,i,0,x) for x,w in allowed)
            a[v][-i],b[v][-i] = a[v][i],-b[v][i]
    # Independent tanh-sinh entry quadratures, no reuse of integrated a,b.
    pairs = sorted({(i,j) for N in N_GRID
                    for i in (-N,-1,0,1,N) for j in (-N,-1,0,1,N) if i<=j})
    errors = {v:mp.mpf(0) for v in VARIANTS}
    pole_error = mp.mpf(0)
    for i,j in pairs:
        # Both pole and archimedean contribution have independent quadrature.
        parts = [L*k/4 for k in range(5)]
        p_direct = mp.quad(lambda x:2*mp.cosh(x/2)*q(mp,L,i,j,x),parts)
        pole_error=max(pole_error,abs(p_direct-pole(mp,L,i,j)))
        r_direct = mp.quad(lambda x:arch_integrand(mp,L,i,j,x),parts)
        if i==j:
            r_direct += arch_const(mp,L)
        for v in VARIANTS:
            direct = p_direct-r_direct-mp.fsum(
                w*q(mp,L,i,j,x) for x,w,e in powers
                if v=="full" or (v=="primes_only" and e==1))
            structured = a[v][i] if i==j else (b[v][i]-b[v][j])/(i-j)
            errors[v]=max(errors[v],abs(direct-structured))
    return L,a,b,errors,pole_error,len(pairs)


def determinant_errors(mp,L, J, xi, spectrum):
    """Compare quotient eigenvalue product with CCM (5.25),(5.27).
    xi here has sum 1; paper's delta_N normalization is sqrt(L)*xi.
    """
    lattice=[2*mp.pi*j/L for j in J]
    error=mp.mpf(0)
    for x,y in ARGUMENTS:
        z=mp.mpc(x,y)
        ratio=mp.fprod(v-z for v in spectrum)/mp.fprod(w-z for w in lattice)
        det=-mp.expm1(-mp.j*z*L)*ratio
        fourier=-2*mp.j*mp.exp(-mp.j*z*L/2)*mp.sin(z*L/2)*mp.fsum(
            v/(z-w) for v,w in zip(xi,lattice))
        error=max(error,abs(det-fourier)/max(1,abs(det),abs(fourier)))
    limit_error=mp.mpf(0)
    for j in (J[0],0,J[-1]):
        idx=J.index(j)
        z=lattice[idx]
        # limit (1-exp(-izL))/(w_j-z) = -i L.
        det=-mp.j*L*mp.fprod(v-z for v in spectrum)/mp.fprod(
            w-z for k,w in enumerate(lattice) if k!=idx)
        fourier=-mp.j*L*xi[idx]
        limit_error=max(limit_error,abs(det-fourier)/max(1,abs(det),abs(fourier)))
    # At j=N+1 there is no pole of the finite ratio; tail zero remains.
    outside=2*mp.pi*(J[-1]+1)/L
    assert all(outside!=w for w in lattice)
    return error,limit_error


def analyze(mp,L,J,a,b,direct_error):
    """Return no spectrum if finite hypotheses or numerical checks fail."""
    Q=mp.matrix(divided_difference(J,a,b))
    d=len(J)
    D=mp.diag(J)
    eta=mp.matrix([1]*d)
    beta=mp.matrix([b[i] for i in J])
    tol=mp.power(10,-mp.mp.dps+8)
    scale=normscale(mp,Q)
    symmetry=maxabs(mp,Q-Q.T)
    reflection=max(abs(Q[i,j]-Q[d-1-i,d-1-j]) for i in range(d) for j in range(d))
    comm=maxabs(mp,D*Q-Q*D-(beta*eta.T-eta*beta.T))
    E,U=mp.eigsy(Q)
    eig_res=maxabs(mp,Q*U-U*mp.diag(E))/scale
    orth=maxabs(mp,U.T*U-mp.eye(d))
    gap=E[1]-E[0]
    vec=U[:,0]
    even=max(abs(vec[i]-vec[d-1-i]) for i in range(d))
    normalization=abs(mp.fsum(vec))
    err_est=max(tol*scale, d*direct_error,scale*eig_res)
    out=dict(ground=E[0],gap=gap,entry_error_estimate=err_est,
             symmetry=symmetry,reflection=reflection,commutator=comm,
             ground_evenness=even,ground_sum_abs=normalization,eigen_residual=eig_res,
             orthogonality=orth)
    if (max(symmetry,reflection,comm)>d*err_est or
            eig_res>tol or orth>tol or gap<=10*err_est or
            even>20*err_est/gap or normalization<=20*err_est/gap):
        out["status"]="unresolved_ground_or_matrix"
        return Q,out
    xi=vec/mp.fsum(vec)
    T=Q-E[0]*mp.eye(d)
    # Orthogonal complement of ground state, metric diag(E_i-E_0).
    Uq=U[:,1:]
    weights=[E[i]-E[0] for i in range(1,d)]
    cond=weights[-1]/weights[0]
    dp=mp.matrix(perturbation(J,list(xi)))
    # Null preservation and weighted self-adjointness before quotienting.
    null=maxabs(mp,dp*xi)/normscale(mp,dp)
    weighted=maxabs(mp,T*dp-dp.T*T)/max(1,normscale(mp,T)*normscale(mp,dp))
    B=Uq.T*dp*Uq
    H=mp.matrix(d-1)
    for i in range(d-1):
        for j in range(d-1):
            H[i,j]=B[i,j]*mp.sqrt(weights[i]/weights[j])
    skew=maxabs(mp,H-H.T)/normscale(mp,H)
    # Amplification by quotient conditioning/normalization is explicit.
    budget=20*tol*max(1,mp.sqrt(cond),1/normalization)*max(1,scale/gap)
    out.update(metric_rank=d-1,metric_condition=cond,
               null_residual=null,weighted_residual=weighted,quotient_skew=skew,
               quotient_budget=budget)
    if budget>=mp.mpf("1e-6") or max(null,weighted,skew)>budget:
        out["status"]="unresolved_quotient"
        return Q,out
    # Only after raw skew check: remove numerical roundoff antisymmetry.
    Hs=(H+H.T)/2
    V,W=mp.eigsy(Hs)
    qres=maxabs(mp,H*W-W*mp.diag(V))/normscale(mp,H)
    qorth=maxabs(mp,W.T*W-mp.eye(d-1))
    spectrum=[2*mp.pi*v/L for v in V]
    par=max(abs(spectrum[i]+spectrum[-1-i]) for i in range(d-1))
    deterr,limerr=determinant_errors(mp,L,J,xi,spectrum)
    out.update(quotient_residual=qres,quotient_orthogonality=qorth,
               spectrum_pair_error=par,determinant_error=deterr,lattice_limit_error=limerr)
    if max(qres,qorth,par/max(1,maxabs(mp,spectrum)),deterr,limerr)>budget:
        out["status"]="unresolved_spectral_checks"
        return Q,out
    out.update(status="resolved_at_precision",spectrum=spectrum,xi=list(xi))
    return Q,out


def serialize(mp,value):
    if isinstance(value,(list,tuple)):
        return [serialize(mp,x) for x in value]
    if isinstance(value,dict):
        return {k:serialize(mp,v) for k,v in value.items()}
    if isinstance(value,mp.mpf):
        return mp.nstr(value,mp.mp.dps)
    return value


def construct(mp, precisions=PRECISIONS, variants=VARIANTS):
    """All spectral calculations and ablations completed before evaluation."""
    prior={}
    rows=[]
    times=[]
    for digits in precisions:
        mp.mp.dps=digits
        t=time.monotonic()
        nodes,weights=mp.gauss_quadrature(NODE_COUNTS[digits],"legendre")
        for X in X_GRID:
            L,aa,bb,direct,pole_err,npairs=build_basis(mp,X,nodes,weights)
            for N in N_GRID:
                J=list(range(-N,N+1))
                for v in variants:
                    matrix,result=analyze(mp,L,J,aa[v],bb[v],direct[v])
                    row=dict(X=X,N=N,variant=v,dps=digits,prime_powers=len(prime_powers(X)),
                             direct_entries=npairs,direct_max_difference=direct[v],
                             pole_max_difference=pole_err,**result)
                    key=(X,N,v)
                    if digits==precisions[0]:
                        prior[key]=(matrix,result)
                    else:
                        low,old=prior[key]
                        delta=maxabs(mp,matrix-low)
                        row["precision_matrix_difference"]=delta
                        row["precision_gap_difference"]=abs(result["gap"]-old["gap"])
                        resolution=10*len(J)*delta
                        if (result["status"]=="resolved_at_precision" and
                            old["status"]=="resolved_at_precision" and
                            min(result["gap"],old["gap"])>resolution):
                            diff=max(abs(x-y) for x,y in zip(result["spectrum"],old["spectrum"]))
                            row["precision_spectrum_difference"]=diff
                            row["status"]="resolved_two_precisions"
                            # Multiplicities are numerical clusters, not exact.
                            uncertainty=max(10*diff,10*result["quotient_budget"]*
                                            max(1,maxabs(mp,result["spectrum"])))
                            row["cluster_tolerance"]=uncertainty
                            clusters=[]
                            for z in result["spectrum"]:
                                if clusters and z-clusters[-1][-1]<=uncertainty:
                                    clusters[-1].append(z)
                                else:
                                    clusters.append([z])
                            row["cluster_sizes"]=[len(c) for c in clusters]
                            row["positive"]=[z for z in result["spectrum"] if z>uncertainty]
                        else:
                            row["status"]="unresolved_cross_precision"
                            row.pop("spectrum",None)
                            row.pop("xi",None)
                    rows.append(serialize(mp,row))
                    print(digits,X,N,v,row["status"],
                          "gap",mp.nstr(result["gap"],5),
                          "cond",mp.nstr(result.get("metric_condition",0),5),flush=True)
        times.append(dict(dps=digits,seconds=round(time.monotonic()-t,3)))
    return dict(source=SOURCE,grid=[list(X_GRID),list(N_GRID)],precisions=list(precisions),
                node_counts={d:NODE_COUNTS[d] for d in precisions},variants=list(variants),python=platform.python_version(),
                mpmath=mp.__version__,times=times,rows=rows)


def validate_frozen(mp, frozen):
    """Post-construction numerical acceptance check, before held-out evaluation.

    Bound the observed spectrum difference by the *lower* precision's
    reported quotient budget times its spectral scale. This is a diagnostic
    consistency test, not a certified eigenvalue error bound.
    """
    mp.mp.dps=max(frozen["precisions"])
    lo, hi=min(frozen["precisions"]),max(frozen["precisions"])
    keys=("X","N","variant")
    prior={tuple(r[k] for k in keys):r for r in frozen["rows"] if r["dps"]==lo}
    results={}
    for r in frozen["rows"]:
        if r["dps"]!=hi or r["status"]!="resolved_two_precisions":
            continue
        key=tuple(r[k] for k in keys)
        old=prior[key]
        budget=mp.mpf(old["quotient_budget"])*max(1,maxabs(mp,[mp.mpf(x) for x in old["spectrum"]]))
        diff=mp.mpf(r["precision_spectrum_difference"])
        results[key]=(diff<=budget, budget, diff)
    return results


def evaluate(mp,frozen):
    """Read saved spectra; ordinates accessed only in this separate stage."""
    validation=validate_frozen(mp,frozen)
    mp.mp.dps=60
    targets=[mp.im(mp.zetazero(j)) for j in range(1,7)]
    out=[]
    for row in frozen["rows"]:
        if row["dps"]!=max(frozen["precisions"]):
            continue
        X,N=row["X"],row["N"]
        # Unperturbed positive lattice is separate from perturbed block.
        base=[2*mp.pi*j/mp.log(X) for j in range(1,min(N,6)+1)]
        outrow=dict(X=X,N=N,variant=row["variant"],status=row["status"],
                    baseline_errors=[abs(x-y) for x,y in zip(base,targets)],
                    tail_first=2*mp.pi*(N+1)/mp.log(X))
        if row["status"]=="resolved_two_precisions":
            accepted,budget,diff=validation[(X,N,row["variant"])]
            outrow.update(precision_consistency=accepted, low_precision_scaled_budget=budget,
                          precision_spectrum_difference=diff)
            if accepted:
                positive=[mp.mpf(s) for s in row["positive"]][:6]
                outrow.update(positive=positive,missing=6-len(positive),
                              errors=[abs(x-y) for x,y in zip(positive,targets)])
            else:
                outrow.update(status="unresolved_spectrum_stability",missing=6)
        else:
            outrow["missing"]=6
        out.append(serialize(mp,outrow))
    return dict(targets=serialize(mp,targets),comparisons=out)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    sub=parser.add_subparsers(dest="action",required=True)
    c=sub.add_parser("construct"); c.add_argument("output",type=Path)
    h=sub.add_parser("construct-high"); h.add_argument("output",type=Path)
    e=sub.add_parser("evaluate"); e.add_argument("frozen",type=Path); e.add_argument("output",type=Path)
    args=parser.parse_args()
    import mpmath as mp
    if mp.__version__!="1.3.0":
        raise SystemExit("Reproduction requires mpmath==1.3.0")
    if args.output.exists():
        raise SystemExit("Refusing to overwrite an existing result")
    if args.action=="construct":
        result=construct(mp)
    elif args.action=="construct-high":
        result=construct(mp,HIGH_PRECISIONS,("full",))
    else:
        data=args.frozen.read_bytes()
        result=evaluate(mp,json.loads(data))
        result["frozen_sha256"]=hashlib.sha256(data).hexdigest()
    args.output.write_text(json.dumps(result,indent=2,sort_keys=True)+"\n")
    print("Wrote",args.output,hashlib.sha256(args.output.read_bytes()).hexdigest(),flush=True)


if __name__=="__main__":
    main()
