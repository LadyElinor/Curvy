# Lattice-wave emergence: first controlled checkpoint

Date: 2026-12-29 (Indianapolis). Parent: `24d8bfb4a7d8f30e062a81a87c3847d8de37614f` on the separate prime-gas spectral integration branch. This is a classical numerical and finite-algebraic investigation inspired by the supplied description of @matterasmachine's video; the original video and its implementation have not been independently reproduced. No identification of a zeta zero, photon, or quantum path amplitude is asserted.

## Models and exact local results

Use lattice units (spacing = time step = speed = 1), populations `(e,w,n,s)`, mass `e+w+n+s`, momentum `(e-w,n-s)`. Collision changes the populations by `(d,d,-d,-d)`, followed by streaming each channel one cell along its velocity.

- Original Boolean HPP: swap a purely horizontal opposed pair with a purely vertical one and vice versa, all other 16 local configurations unchanged.
- User-described 50/50 variant: let `h=min(e,w)`, `v=min(n,s)`, and `d=(v-h)/2`. For integer populations use `d=floor(v/2)-floor(h/2)`; this is a specific deterministic convention, not a claim about the video's rounding/pair matching.
- Separate linear closure: let `q=(1,1,-1,-1)` and `d=-(q·p)/4`. The collision is `C=I-qqᵀ/4`, an orthogonal projection in the Euclidean norm on four population values. It is not the min-pair collision, nor generally its derivative.

Adding a uniform background B to all four directions leaves the fractional rule's transfer unchanged: the two eligible-pair minima each gain B. The perturbation law is thus independent of B and is positively homogeneous, but not additive. Take east-only and west-only unit perturbations. Separately they do not turn; together they become four equal half-unit perturbations. This counterexample persists at arbitrarily small positive amplitude. A large background alone does not justify the linear closure.

The Euclidean squared population norm lost by the linear projection is exactly `(q·p)^2/4`. Streaming is a permutation on each periodic channel. Neither that norm nor the squared density alone is necessarily the physical energy of the gas. In the integer model kinetic energy per particle is constant by the stipulated unit-speed rule.

For a *single oscillatory mode* satisfying `a''+ω²a=0`, with ω≠0, the quadrature `b=a'/ω` gives planar rotation and a conserved mode magnitude. This is conditional on the oscillator equation and normalization. A local density and raw filling rate alone do not establish a closed two-dimensional state, norm preservation, optical intensity, or quantum probabilities.

## Numerical experiments

Run the exact control without external dependencies and the optional numerical track with NumPy. Matplotlib is only needed for plotting.

```sh
python3 scripts/check_lattice_pairs.py
python3 scripts/check_lattice_wave.py --output /tmp/lattice-wave.json --plot /tmp/lattice-wave.png
lake build
lake env lean scripts/audit_lattice_wave.lean
lake env leanchecker -v Curvy.LatticeWave
```

Full numerical values: [lattice-wave-results.json](lattice-wave-results.json). NumPy 2.3.5 / Python 3, 64-bit floating point. Random controls use seed 20261229; finite fractions and integer tests are exact.

| Experiment | Observed result |
|---|---|
| Boolean HPP | All 16 local states conserve mass and momentum and collision is involutive. |
| Eligible integer/fractional and linear controls | 1,296 bounded local configurations per rule; 121 paired-subspace cases; four periodic permutations. Separate NumPy controls run 80 periodic steps each for HPP and rounded integer gas. |
| Fractional pulse on 160×160 grid | After 60 steps, absolute conservation error 1.49e-8 on total mass/momentum (floating point); relative L² difference from linear density field 1.50757. |
| Linear Fourier symbol | At k=0.025, sound-mode phase speeds 0.707118, 0.707107, 0.707107 for axes 0°, 22.5°, 45°. The small-k benchmark is 1/√2. |
| Linear Fourier anisotropy | At k=1.4, phase speeds 0.753320, 0.708363, 0.707107; eigenvalue moduli 0.764842, 0.870944, 1.000000. This is not a uniformly unitary wave. |
| Incident-wave two slits, linear | Screen proxy visibility 0.972817; local maxima y=62,80,99 in ROI 35..125. |
| Incident-wave two slits, eligible fractional | Screen proxy visibility 0.999975; local maxima y=48,60,69,80,90,100,104,111,120 in same ROI. Screen intensity profile differs from linear by relative L² 1.19457. |
| Closed screen | Exactly zero recorded transmitted harmonic amplitude in both models. |
| Fixed open wall, direct sources just beyond slit exits | Linear center intensity 0.0186377 in phase and 3.28576e-7 anti-phase; superposition residual 1.61e-15. Eligible fractional center intensity 0.0616143 in phase and 2.33707e-6 anti-phase. |

The two-slit domain uses 160×160 cells, a reflecting obstacle at x=64 except for two 5-cell slits centered at y=58 and 102, a detector line x=112, sinusoidal driving with period 24 steps, and an absorbing boundary sponge plus uniform 0.996 damping. Both models are propagated for 720 steps; density is demodulated over the last 240 steps. The reported intensity proxy is the squared complex Fourier coefficient of density at the driving frequency, not a measured detector count or energy flux. Sponge and sources break global conservation intentionally. The incident-source profile and direct aperture-source control are different experiments. The latter keeps both apertures open and changes only the phase/weights of the two drives; it shows phase sensitivity in both models and linear superposition only in the linear control. Separate single-aperture runs change the boundary operator and are not used as an exact superposition argument.

A positive fringe/phase-sensitivity result is classical; the different fringe positions, nonadditivity, and dispersive attenuation are decisive distinctions. There is no grid-refinement, frequency sweep of the *nonlinear slit* experiment, convergence bound, detector calibration, single-photon experiment, electromagnetic vector field, or relativistic invariance test in this checkpoint. Visibility is the extrema contrast on the indicated finite ROI, not a fitted optical visibility. No claim of exact circularity is made.

## Lean and arithmetic interfaces

[LatticeWave.lean](../Curvy/LatticeWave.lean) proves:

- transfer, fractional pair collision and linear closure conserve local mass and both momentum components;
- nonnegative fractional input stays nonnegative; streaming through any finite permutation preserves sum;
- the linear projection kills imbalance, is idempotent and loses the stated squared norm, hence is not an isometry;
- on paired populations, the half-exchange is exactly the mean, and a concrete counterexample establishes failure of additivity off that subspace;
- real-plane rotation and the two-wave interference identity;
- its two-label paired subspace is exactly the existing `Packet.average (Fin 2)`;
- the common/difference multipliers 1 and 0 have unit alternating trace in the existing `TwoLabel.supertrace` (with matched degree-one return).

The trace identity is a finite local calculation. It does not select an arithmetic prime, produce the centered forward/backward weights, identify prime-circle lengths, recover a Frobenius action, or supply the global exterior-complex trace. The existing `scattering_atom_obstruction`, reverse-return mismatch, and prior spectral controls remain in force.

## Next gates

1. Extend numerical tests to rotated sources, wavelength and grid refinement, record wavefront anisotropy/dispersion and a convergence criterion. Repeat physical fractional and rounded integer experiments with different population scales, backgrounds and rounding policies.
2. Implement a triangular six-velocity FHP control and a standard scalar wave-equation reference; compare dispersion, attenuation, and stable time-step constraints.
3. Compare with an explicitly norm-preserving quantum walk and discrete Maxwell reference, keeping vector polarization and electromagnetic energy distinct from density. Investigate detector statistics only as a separate hypothesis.
4. Develop general finite-graph collision/streaming operators with explicit inner products, adjoints and a trace-preserving chain map. Test whether coarse-graining commutes with signed return and refinement; require both the existing forward and backward centered weights, asymmetric test functions, blank windows and real-place terms before any arithmetic interpretation. Compare the Frobenius review branch separately; do not merge it or infer arithmetic coefficients from an optical analogy.
5. Extend Lean from a finite permutation sum and paired projection to a finite global lattice, spectral symbol and explicit hypotheses for limits. No continuum-limit or quantum-measurement theorem is claimed.

## References and limits

- J. Hardy, O. de Pazzis, Y. Pomeau, *Molecular dynamics of a classical lattice gas: Transport properties and time correlation functions*, Phys. Rev. A 13 (1976), 1949. https://doi.org/10.1103/PhysRevA.13.1949
- U. Frisch, B. Hasslacher, Y. Pomeau, *Lattice-Gas Automata for the Navier-Stokes Equation*, Phys. Rev. Lett. 56 (1986), 1505. https://doi.org/10.1103/PhysRevLett.56.1505
- D. A. Meyer, *From quantum cellular automata to quantum lattice gases*, J. Stat. Phys. 85 (1996), 551–574. https://arxiv.org/abs/quant-ph/9604003

## Verification record

- Lean 4.36.0 (release commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`), Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, existing identical parent module sources and cached compilation products reused read-only.
- New module elaborated; 15 theorem-specific axiom checks report only propext, Classical.choice, Quot.sound; `leanchecker -v Curvy.LatticeWave` exited 0.
- Exact parent root with one added import elaborated against the cached unchanged dependencies. Project-wide audit passed: 5,381 declarations, 261 Curvy modules, including reachability from root. This is not a fresh full `lake build` or replay of every existing module.
- Exact Python lattice controls and optimized-execution refusal passed; optional NumPy run including physical and linear phase, closed-screen and finite checks passed.
- All 25 default Python control scripts (the 24 parent controls plus the new exact lattice control) passed independently with their expected optimized-mode refusals on the parent source snapshot plus the new files. Full root replay and all topic-specific audit scripts were not rerun.
