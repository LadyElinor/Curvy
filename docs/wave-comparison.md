# Matched physical refinement: square vs six-direction lattice waves

Parent: Curvy PR #5 head `2356a2dd6174a0eb1031d0a95b268216901c3fe3`, 2026-12-30. This is a stacked review, not a merger or a claim that classical particles realize quantum mechanics. See [earlier geometry](wave-geometry.md), [finite pair study](lattice-wave.md) and [refinement and traces](wave-refinement.md).

## 1. Model contract

* D2Q4 square HPP Boolean occupied-channel collision (opposite pairs only, cyclic order); D2Q6 FHP-inspired Boolean table from PR #5 (opposite pairs, opposite holes, alternating triples; independently randomized chirality at each site/time). No rest channel.
* Fractional square min-eligible-pair rule from checkpoint I (distinct from Boolean HPP).
* An independent-site product-Bernoulli expectation **mean-field** model for each Boolean rule, which explicitly discards correlations after each collision. It is nonlinear; it is not the microscopic automaton. Uniform filling p=1/2.
* Two linear models: rank-three moment projection P and the derivative J of the product-Bernoulli map at p=1/2. P_ij=(1+2 v_i·v_j)/n. These coincide for square HPP at half filling but do not coincide for the six-channel collision.
* The independent standard scalar reference solves the scalar wave equation by nearest-neighbor centered differences and leapfrog time differences. The triangular Laplacian has prefactor 2/3; both use c=1/sqrt(2), physical lattice spacing h and scalar time step h/2. The exact continuum reference has c independent of angle, no dispersion or attenuation; the discrete scalar approximation has no Fourier attenuation under its stable CFL condition. No scalar amplitude is interpreted as electromagnetic intensity or as a probability.

For Boolean occupancy vector s, collision T_sigma(s), and independent occupancies with probabilities f_i, let F_i(f) = expectation of (T_sigma(s))_i, averaging equally over sigma=±. Since both tables permute states and conserve mass, uniform filling is stationary. The derivative at half filling is

    J_ij = (1/2^n) sum_s [(T_+(s))_i+(T_-(s))_i](2 s_j-1).

Finite enumeration gives J4=P4 and

    J6 = P6 + (5/8)(I-P6)
       = circulant(13/16, 1/8, 0, -1/16, 0, 1/8).

The collision eigenvalues are 1 on the conserved sector and 5/8 on the kinetic complement (multiplicity three each); trace 39/8. These are collision eigenvalues before streaming. At other fillings the Jacobian changes; exact conservation was also checked at 1/4 and 3/4. The finite table and derivative algebra do not justify molecular chaos in the true gas.

## 2. Fourier refinement, fixed physical wavelength

Physical particle speed 1 (time step h); physical wavelength 8, K=2π/8 and acoustic period T=8/c. For each spacing h, use q=hK(cos θ,sin θ) and U=D(q)C, where C=P or J and D_jj=exp(-i v_j·q). Track the positive-frequency acoustic eigenbranch by normalized eigenvector overlap from small q in 32 continuation steps at 121 angles across the full circle. Max residual < 1e-12. This is numerical branch tracking, not a proven spectral gap.

Phase speed = arg(z)/(Kh). Attenuation rate γ = -log|z|/h, amplitude retained over a continuum period = exp(-γ T). These are physical-unit quantities; comparing eigenvalue moduli alone as h changes is misleading. Speed spread is (max−min)/mean across directions, not absolute dispersion error.

| h | square P=J speed spread | triangular P | triangular J | square scalar | triangular scalar |
|--:|--:|--:|--:|--:|--:|
| 1 | 1.8710% | 0.04833% | 10.0104% | 1.3030% | 0.006757% |
| 0.5 | 0.44443% | 0.002961% | 3.45813% | 0.32236% | 0.0004152% |
| 0.25 | 0.10975% | 0.0001841% | 0.41488% | 0.08038% | 0.00002584% |
| 0.125 | 0.02736% | 0.00001149% | 0.03121% | 0.02008% | 0.000001613% |
| 0.0625 | 0.006834% | 0.000000718% | 0.002046% | 0.005019% | 0.000000101% |

The square projection speed spread is empirical order 2.007, triangular projection 4.003, triangular Jacobian 3.590 (fit over h<=.5), square scalar 2.002, triangular scalar 4.003. The triangular Jacobian is worse than square HPP until the finest spectral grid, even though both have the same continuum target speed. At h=.25 the triangular P max speed is .707569; triangular J max speed is .720801. At h=1 the triangular J speed ranges .74422–.82324. The anisotropy improvement of the projection is genuine and robust to refinement; it cannot be unconditionally transferred to the actual kinetic dynamics.

Attenuation is distinct from angular variation:

| h | square P=J γ range | triangular P γ range | triangular J γ range |
|--:|--:|--:|--:|
| 1 | .000013–.079174 | .037553–.038537 | .063246–.135499 |
| .5 | .0000065–.038803 | .019152–.019276 | .064147–.065996 |
| .25 | .0000032–.019308 | .009623–.009638 | .037508–.039824 |
| .125 | .0000016–.009642 | .004817–.004819 | .020246–.020654 |
| .0625 | .0000008–.004820 | .002409–.002410 | .010358–.010413 |

The improvement in attenuation *isotropy* does not imply lower attenuation in all directions. All three projected/Jacobian attenuation rates decrease toward zero in the fine regime. The continuum no-attenuation limit is supported here numerically only. Scalar reference Fourier attenuation is exactly zero under the stable leapfrog formula; it still disperses on finite grids.

## 3. Direct Boolean gas, independent replicas

Periodic square or axial triangular grids, independently sampled initial Bernoulli occupancies with a traveling acoustic perturbation of amplitude .045 (per-channel background .5). Each of 12 independent replicas evolves actual 0/1 occupancies; no product refactorization is performed. For triangular collisions, chirality is independently chosen at each site and step. A discrete Fourier coefficient of density is measured per replica and globally conserved integer mass and axial momentum are checked per replica. A complex linear Jacobian prediction is propagated from the same **expected** initial mode. The phase and log amplitude slopes are fitted to the ensemble mean over .2–.8 nominal continuum periods, with a 120-replica-resampling bootstrap for descriptive 95% intervals (not rigorous coverage with only 12 independent replicas).

Modes: square (5,0),(3,4) on 40,80,160 square tori, triangle (7,0),(8,3) on 64,128,256 axial tori. Each pair has equal physical reciprocal norm within its geometry; h is chosen to make the physical wavelength exactly 8. Triangular h=1.01036,.50518,.25259 (about 1% different from square); sample directions differ (0°,53.13° versus −30°,−8.21°). These are paired-direction checks, not exhaustive angular maxima or cross-geometry identical directions.

| h (approx) | square speed, direction 1 / 2 | triangle speed, direction 1 / 2 |
|--:|--:|--:|
| 1 | .71059 / .70655 | .89239 / .76924 |
| .5 | .70876 / .71053 | .76174 / .75171 |
| .25 | .70617 / .70735 | .72546 / .72194 |

At the finest triangular resolution, descriptive intervals are [.72243,.72906] and [.71779,.72583], overlapping. Square intervals [.69988,.71154] and [.70433,.71047] also overlap. The triangular direction difference clearly declines as h shrinks, but these samples do **not** establish superior microscopic angular isotropy or a hydrodynamic-limit theorem. A negative fitted attenuation rate in a square direction at h=.5 has interval including zero and is not a growth eigenmode. Fine triangular Fourier series errors relative to the Bernoulli Jacobian prediction are .015 and .011, vs .079 and .026 at coarse spacing. Such finite agreement does not prove independence or closure; correlations, filling and amplitude dependence remain open.

## 4. Slits: matched geometry, different microscopic status

Physical rectangle 48×32 (with a damping strip of width 5); wall centered at x=16, thickness 1.6, apertures centered at y=±5 with width 3; detector x=32, y in [-10,10], interpolated at 81 common physical sample points. Incident harmonic strip at x=8, fixed wavelength 8, six periods, demodulation over final two nominal periods. h=1,.5,.25. Gas bounce-back is compared with scalar Neumann blocked links; both use a zero outer guard and a smoothly increasing sponge, although the discrete boundary operators are not identical. The source is density forcing for gas and its time derivative for the scalar wave. Absolute peaks are reported, but profile comparisons normalize each squared harmonic amplitude to its own peak. This is a density/field proxy, not a photon or quantum probability.

The slit experiment uses deterministic population/mean-field models and the separate scalar reference, not direct Boolean particle ensembles; a noisy microscopic slit run with calibrated sources, detector noise estimates and replicate averaging is a separate follow-up. The fractional square rule is deliberately tested separately.

An initial development run without an explicit outer guard on the skew axial array had closed-screen scalar leakage up to roughly 0.8% (wrap seam in physical x). It was rejected. The corrected experiment zeros the outer physical guard and asserts closed-to-open maximum detector amplitude below 1e-6 for each run. Same-geometry coherent sources immediately beyond both slits supply an independent plus/minus phase test; changing the source rather than the wall makes linear superposition meaningful. Finite boundaries, detector sampling and unequal numerical dissipation mean that the finest triangular scalar solution is only a numerical comparator, not a certified continuum truth.

### Slit outcomes

Relative L² error of peak-normalized screen intensity to the finest triangular scalar reference (common physical sample grid):

| model | h=1 | h=.5 | h=.25 |
|---|---:|---:|---:|
| square projection / Bernoulli mean-field (weak drive) | .504 | .210 | .159 |
| square fractional eligible-pair | 1.282 | 1.263 | 1.259 |
| triangular projection | .247 | .211 | .210 |
| triangular Jacobian / Bernoulli mean-field (weak drive) | .291 | .240 | .278 |
| square scalar | .096 | .080 | .059 |
| triangular scalar | .078 | .033 | 0 (reference) |

The triangular projection initially produces a closer scalar pattern and has smaller successive profile changes (.0784 and .0279) than the square projection (.393 and .159). But at the finest grid square projection has the lower distance to the chosen reference. The triangular Jacobian does not monotonically improve in this slit setup. Its peak squared detector response at h=.25 is 3.67e-7, versus 3.18e-6 for triangular projection and 1.32e-5 for triangular scalar (source/response normalization differs). Thus uniform bulk angular isotropy does not guarantee better diffraction with boundaries, source coupling and attenuation. Fractional square profiles remain far from the scalar reference. Neither observed fringe visibility nor convergence of a normalized shape is a quantum measurement theorem.

All 24 corrected incident/closed model-grid comparisons passed the leakage threshold. In the fixed-geometry h=.5 phase test, relative complex superposition residuals were 2.68e-16 (square projection), 2.30e-16 (triangular projection), 9.66e-16 (triangular scalar), and 3.25e-8 (nonlinear triangular mean-field, weak drive); center anti-phase intensities were near zero. Linear superposition is independently checked, not inferred from similar pictures.

## 5. Lean and reproduction

- `Curvy.WaveComparison`: triangular sixth moment and nonradial physical-axis comparison; integer table numerator and the rational mean-field Jacobian table, decomposition, conserved/kinetic sectors, trace, and quadratic spectral identity. The latter is for the collision matrix, not the streaming symbol; no dispersion-order or limit theorem is claimed.
- `scripts/check_wave_comparison_exact.py`: dependency-free exact checks for both chiralities, three filling fractions and Jacobian entries; added to the existing default verification list.
- `scripts/check_wave_comparison.py`: requires NumPy; seed, grid, angle, raw complex Fourier series, profile arrays and uncertainty intervals in [results](wave-comparison-results.json).

Run from repo root:

```sh
python3 scripts/check_wave_comparison_exact.py
OPENBLAS_NUM_THREADS=1 python3 scripts/check_wave_comparison.py --output /tmp/wave-comparison.json
lake build Curvy.WaveComparison
lake env lean scripts/audit_wave_comparison.lean
lake env leanchecker -v Curvy.WaveComparison
```

The numerical run was split into unchanged spectra/Boolean ensembles and the corrected guarded slit routine after the wrap seam was detected. The final JSON combines those results; the published script reproduces the complete corrected experiment. The two Python scripts refuse -O.

Remaining gates: prove sound-branch continuity/gap and asymptotic dispersion/attenuation estimates for P and for J; test more fillings and perturbation amplitudes, different FHP variants, more angles and larger ensembles; calibrate a microscopic slit source and detector with uncertainty, compare source-free boundary-independent refinement; distinguish stable scalar reference from full continuum PDE proof. The classical models and their geometric identities do not establish Born probabilities, Maxwell emergence, an arithmetic spectral realization, or RH.

### Verification receipt

Lean 4.36.0 (release commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`), using the previous pinned mathlib cache and matching parent WaveGeometry source blob `f9ef3f0fa6cea62e7aa9d4dfc58103703e964c07`. New module compiled directly to an olean with `lean -o` and replayed with `leanchecker -v Curvy.WaveComparison`, both exit 0. All nine theorem axiom audits returned only propext, Classical.choice and Quot.sound. The root import was added; a root elaboration attempt stopped at the unavailable cached preexisting AbsoluteMoebius module, so neither a clean full Lake build nor all-module replay/default-suite execution is claimed here. New exact and numerical controls, bytecode compilation and both optimized-mode refusal tests ran successfully. Numerical results use NumPy 2.3.5. The full project verification remains a review gate.
