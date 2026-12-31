"""Analyze two paired Boolean ensembles. Accepts raw JSON or .json.gz."""
import gzip
import json
import sys
import numpy as np


def wavelength(z):
    # Equally spaced stations. Unwrap each replicate-mean profile independently.
    phase = np.unwrap(np.angle(z), axis=-1)
    x = np.arange(phase.shape[-1], dtype=float)
    x -= x.mean()
    slope = phase @ x / (x @ x)
    return 2*np.pi / np.where(slope > 0, slope, np.nan)


def summarize(record):
    d = record['design']
    rng = np.random.default_rng(81373)
    output = dict(h=record['h'], cases={})
    count = d['resamples']
    for name, case in record['cases'].items():
        a = np.array([p['delta'] for p in case['pairs']])
        z = a[..., 0] + 1j*a[..., 1]
        scalar = np.array(case['reference']) @ np.array([1, 1j])
        n = len(z)
        if name == 'closed':
            if np.any(z) or np.any(scalar):
                raise ValueError('closed-wall leakage')
            output['cases'][name] = dict(pairs=n, max_abs=0)
            continue
        mu = z.mean(0)
        se = z.std(0, ddof=1)/np.sqrt(n)
        row = dict(pairs=n)
        if name == 'free':
            stations = z[:, 11:]
            if not np.allclose(np.diff(d['stations']), 1):
                raise ValueError('station spacing must be one')
            boots = wavelength(stations[rng.integers(n, size=(count,n))].mean(1))
            valid = np.isfinite(boots)
            lo, hi = np.quantile(boots[valid], [.025, .975])
            minimum = np.min(abs(mu[11:])/se[11:])
            row.update(wavelength=float(wavelength(mu[11:])), ci95=[lo, hi],
                       invalid_fits=int(sum(~valid)), min_station_snr=minimum,
                       scalar_wavelength=float(wavelength(scalar[11:])),
                       phase_unwrapped=np.unwrap(np.angle(mu[11:])).tolist(),
                       passed=bool(valid.all() and minimum >= d['minStationSNR'] and
                                   lo >= d['target']*(1-d['relativeTolerance']) and
                                   hi <= d['target']*(1+d['relativeTolerance'])))
        else:
            norm = np.linalg.norm
            snr = norm(mu)/norm(se)
            # Preserve within-screen correlation. Randomize the sign of an entire
            # pair (phase 0 or pi), not individual bins or autocorrelated samples.
            flips = rng.choice([-1.,1.], size=(count,n))
            null = norm(flips @ z/n, axis=1)
            p = (1+np.count_nonzero(null>=norm(mu)))/(count+1)
            power = abs(mu)**2-se**2
            row.update(screen_snr=snr, phase_null_p=p,
                       positive_bins=int(sum(power>0)), cross_power=power.tolist(),
                       scalar_power=(abs(scalar)**2).tolist(),
                       passed=bool(snr >= d['minScreenSNR'] and p <= d['maximumPhaseNullP']))
        output['cases'][name] = row
    output['all_open_cases_pass'] = all(output['cases'][k]['passed']
                                        for k in ('free','open','upper','lower'))
    # Exploratory central excess over separately measured one-slit powers.
    # Each aperture condition uses independent seeds. Resample entire screens.
    def central_power(samples):
        return abs(samples.mean(-1))**2 - samples.var(-1, ddof=1)/samples.shape[-1]
    point, reference = 0., 0.
    draws = np.zeros(count)
    for name, sign in [('open', 1), ('upper', -1), ('lower', -1)]:
        case = record['cases'][name]
        center = np.array([p['delta'][5] for p in case['pairs']]) @ np.array([1, 1j])
        point += sign*central_power(center)
        draws += sign*central_power(center[rng.integers(len(center), size=(count,len(center)))])
        reference += sign*sum(x*x for x in case['reference'][5])
    output['central_excess'] = dict(estimate=point, ci95=np.quantile(draws, [.025,.975]).tolist(),
                                   scalar_separate_units=reference)
    return output


def read(path):
    with (gzip.open if path.endswith('.gz') else open)(path, 'rt') as f:
        return json.load(f)


if __name__ == '__main__':
    records = [read(p) for p in sys.argv[1:]]
    if sorted(r['h'] for r in records) != [.5, 1]:
        sys.exit('supply the h=1 and h=0.5 records')
    print(json.dumps([summarize(r) for r in records], indent=2, allow_nan=False))
