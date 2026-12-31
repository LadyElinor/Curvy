"""Fixed-wall analysis. Pass eight raw JSON or gzipped JSON shards."""
import gzip
import json
import sys
import numpy as np

MODES = [*range(0,360,45), 'upper','lower','uniform','switch']


def load(paths):
    rows = []
    for path in paths:
        with (gzip.open if path.endswith('.gz') else open)(path,'rt') as f:
            rows.extend(json.load(f))
    rows.sort(key=lambda r:r['i'])
    repeats = [r for r in rows if r['seed']>=60123817]
    rows = [r for r in rows if r['seed']<60123817]
    gas, wave, independent = [], [], []
    for mode in MODES:
        group = [r for r in rows if r['mode']==mode]
        if [r['i'] for r in group] != list(range(64)):
            raise ValueError('missing or duplicate seed block')
        if any(r['seed'] != 19123817+7919*r['i'] for r in group):
            raise ValueError('broken seed pairing')
        if mode in ('uniform','switch'):
            second = [r for r in repeats if r['mode']==mode]
            if len(second)!=64 or any(b['seed']!=60123817+7919*a['i'] or
                    any(a.get(k)!=b.get(k) for k in ('i','phase','signs','ref'))
                    for a,b in zip(group,second)):
                raise ValueError('random schedule mismatch')
            independent.append(np.array([r['z'] for r in second]) @ [1,1j])
        gas.append(np.array([r['z'] for r in group]) @ [1,1j])
        refs = np.array([r['ref'] for r in group if 'ref' in r]) @ [1,1j]
        if len(refs) != (64 if mode in ('uniform','switch') else 1):
            raise ValueError('scalar count')
        wave.append(np.broadcast_to(refs,(64,13)))
    return np.array(gas), np.array(wave), np.array(independent)


def power(x):
    # Off-diagonal pair average. Retains negative noise-corrected values.
    return abs(x.mean(1))**2 - x.var(1,ddof=1)/x.shape[1]


def analyze(z):
    mu=z.mean(1)
    p=power(z)[:,:11]
    center=p[:,5]
    se=z.std(1,ddof=1)/8
    spread=np.linalg.norm(se[:,:11],axis=1)
    snr=np.linalg.norm(mu[:,:11],axis=1)/np.where(spread>1e-13,spread,np.inf)
    # Remove all diagonal terms, including duplicate indices in resamples.
    # Each row of weights resamples whole seed blocks across every condition.
    rng=np.random.default_rng(20261231)
    w=rng.multinomial(64,np.full(64,1/64),size=4000)
    a=z[:,:,5]
    bp=(abs(w@a.T)**2 - (w*w)@(abs(a.T)**2))/(64**2-(w*w).sum(1)[:,None])
    def ci(x):
        return np.quantile(x,[.025,.975],axis=0).T.tolist()
    u,l=mu[8,:11],mu[9,:11]
    predicted=u+np.exp(-1j*np.arange(8)*np.pi/4)[:,None]*l
    residual=np.linalg.norm(mu[:8,:11]-predicted)/np.linalg.norm(mu[:8,:11])
    return dict(center=center.tolist(),center_ci=ci(bp),screen_power=p.tolist(),
                aligned_minus_opposed=float(center[0]-center[4]),
                difference_ci=ci(bp[:,0]-bp[:,4]),
                random_minus_upper_ci=ci(bp[:,10:]-bp[:,8:9]),
                phase_only_model_relative_field_error=float(residual),
                screen_snr=[float(v) if v else None for v in snr],
                upstream_relative_phase_deg=np.angle(mu[:8,11]*mu[:8,12].conj(),deg=True).tolist())


def report(gas,wave,independent):
    # Estimate schedule-conditional harmonic power before averaging schedules.
    cross = (gas[-2:,:,:11]*independent[:,:,:11].conj()).real
    scalar = abs(wave[-2:,:,:11])**2
    indices = np.random.default_rng(2027).integers(64,size=(4000,64))
    random_power = {}
    for i,name in enumerate(('uniform','switch')):
        center=cross[i,:,5]
        random_power[name]=dict(center=float(center.mean()),
            center_ci=np.quantile(center[indices].mean(1),[.025,.975]).tolist(),
            scalar_center=float(scalar[i,:,5].mean()),
            screen=cross[i].mean(0).tolist(), scalar_screen=scalar[i].mean(0).tolist())
    b,s=analyze(gas),analyze(wave)
    # Normalize by one global in-phase center value for each model.
    x,y=[np.array(r['screen_power'])[:8]/r['center'][0] for r in (b,s)]
    return dict(schedule_conditional=random_power,modes=MODES,boolean=b,scalar=s,
                center_normalized_rmse=float(np.sqrt(np.mean((x[:,5]-y[:,5])**2))),
                full_screen_normalized_rmse=float(np.sqrt(np.mean((x-y)**2))))


if __name__=='__main__':
    print(json.dumps(report(*load(sys.argv[1:])),indent=2,allow_nan=False))
