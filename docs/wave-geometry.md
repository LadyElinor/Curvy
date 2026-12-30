# Emergent wave geometry II — isotropy, phase and reversible evolution

Date: 2026-12-30 (Indianapolis). Parent: `9d10c4efa260fc30345821cfa1f897f80272ee71` on the isolated lattice-wave review branch. See [checkpoint I](lattice-wave.md). This tranche implements controlled classical, unitary and electromagnetic benchmarks without identifying them with one another. No original X implementation, physical photon detector, or arithmetic conjecture is reproduced by these controls.

## 1. Why six directions improve rotational symmetry

Use the four cardinal directions for D2Q4 and the six unit directions separated by 60° for D2Q6 on a triangular lattice. The latter is the geometry of the hexagonal FHP lattice; it is not a honeycomb graph with three neighbors.

For a vector k=(x,y), the exact fourth directional moments are

- square: Σ(v·k)^4 = 2(x^4+y^4);
- triangular: Σ(v·k)^4 = (9/4)(x²+y²)^2.

The square answer changes under a rotation by 45° at fixed |k|; the triangular answer does not. The sixth moment can still distinguish directions. Hence this is fourth-moment isotropy, not exact rotational invariance of an entire finite lattice.

In scaled coordinates (2v_x, 2v_y/√3), the six integer velocities are (2,0),(1,1),(-1,1),(-2,0),(-1,-1),(1,-1). Their second and fourth moments on (x,y) are 4(3x²+y²) and 4(3x²+y²)^2. The exact checks do not require approximate trigonometry.

### Explicit Boolean model

The FHP-inspired variant uses opposite pairs, opposite holes in four-particle states, and alternating triples. For chirality +, the pair masks 9→18→36→9, complement masks 54→45→27→54, and triple masks 21↔42; other states are fixed. Chirality − reverses those maps. Accordingly every local map is a permutation of the 64 states. The axial integer momentum is exact. This is a deliberately specified six-channel variant, not a claim of reproducing every FHP collision table. It has no rest particle.

Both chiralities conserve Boolean mass and momentum in all 64 states. The direct set-based implementation was compared against an independent exact bitmask table. A random 31×37 periodic lattice was advanced 120 steps using alternating global chirality; reversing advection and chirality recovered every original bit exactly. This proves a finite test of microscopic reversibility, not the constitutive continuum law of the nonlinear gas.

## 2. Fourier control and independent scalar wave reference

The moment matrix M has rows (1, v_x, v_y). Its rows have squared norms n,n/2,n/2 and are pairwise orthogonal. The separate **linear** closure is the orthogonal projector

    P_ij = (1 + 2 v_i·v_j)/n.

Its trace is 3 for each geometry. The Fourier streaming symbol is D(k)=diag(exp(-i v_j·k)); U(k)=D(k)P. The positive-frequency nonzero eigenvalue with largest principal phase is the branch tracked in this bounded sweep. No nonlinear gas linearization is assumed. The acoustic reference speed is 1/√2 in lattice units.

We sampled 361 angles over [0,2π), eight wave numbers, and both lattices. Speed spread is (max−min)/mean across the angles, not the absolute phase-speed error relative to the continuum. Modulus spread is max−min of the selected eigenvalue's modulus. Both can be low even when direction-independent dispersion or attenuation is large.

| k | Square relative speed spread | Triangular relative speed spread | Square modulus spread | Triangular modulus spread |
|---:|---:|---:|---:|---:|
| 0.1 | 2.83863e-4 | 1.23751e-7 | 1.24972e-3 | 2.60227e-7 |
| 0.4 | 4.61479e-3 | 3.18911e-5 | 1.99330e-2 | 6.59075e-5 |
| 0.8 | 1.94639e-2 | 5.20858e-4 | 7.89375e-2 | 1.01770e-3 |
| 1.4 | 7.02719e-2 | 5.14149e-3 | 2.35153e-1 | 8.56586e-3 |

At k=0.1 the triangular speed spread is about 2,294 times smaller; at k=0.4 about 145 times smaller. At k=1.4 the triangular mode is still attenuated (eigenvalue modulus 0.8852–0.8938). Better isotropy does not mean no damping.

Fitted log-log slopes over k=0.05,0.1,0.2,0.4:

| metric | square | triangular |
|---|---:|---:|
| phase-speed spread | 2.0077 | 4.0032 |
| modulus spread | 1.9985 | 3.9948 |
| scalar finite-difference reference speed spread | 2.0017 | 4.0027 |

The scalar control uses the square nearest-neighbor Laplacian and 2/3 times the six-neighbor Laplacian on the triangular lattice, with time step 0.5 and matched c=1/√2. Fourier leapfrog dispersion is computed directly from its symbol, not fitted to the lattice gas. The fourth-moment calculation and numerical slopes agree. The slopes are empirical over four sample points, not a proved asymptotic error bound or spatial solution convergence theorem. A separate nonlinear FHP macroscopic dispersion experiment remains to be performed.

## 3. Exact phase-preserving collision family

Let P be any self-adjoint idempotent on a finite complex vector space and Q=I−P. Define

    C_alpha = P + alpha Q.

Then C_alpha preserves the P projection and

    C_alpha* C_alpha = P + |alpha|² Q.

Consequences:

- alpha=0 is the original irreversible projection, eliminating contrast;
- 0<|alpha|<1 damps contrast;
- |alpha|=1 preserves the squared complex norm exactly; the inverse is the adjoint;
- |alpha|>1 amplifies contrast;
- if Q≠0, unitarity holds **if and only if** |alpha|=1.

For the real reflection alpha=−1, the square and triangular coins send a positive single-channel input to a vector with minimum component −1/2 and −1/3, respectively. This is a concrete obstruction to interpreting such a reflection as a nonnegative particle-count transfer.

More generally, for a real nonnegative orthogonal matrix, distinct columns have zero inner product. Each summand in that product is nonnegative, so their supports are disjoint; each row has at most one nonzero coordinate. Unit row norm makes that coordinate 1; square orthogonality makes the matrix a permutation. Thus a nonnegative linear probability mixer cannot be a nontrivial unitary amplitude mixer **on the same channel coordinates and Euclidean norm**. A reversible Boolean configuration permutation is not excluded; it acts on the much larger microstate space and does not establish coherent phase superposition of coarse population observables.

The numerical control retained alpha=exp(0.7i), streamed on both periodic lattices for 200 steps, then applied the exact inverse algorithm for 200 steps.

| Control | square | triangular |
|---|---:|---:|
| max relative squared-norm drift | 1.38e-14 | 6.22e-15 |
| inverse relative L² error | 1.35e-14 | 1.81e-14 |
| max symbol eigenvalue modulus error | 2.00e-15 | 2.33e-15 |

The exact algebra, not these floating-point residuals, supplies the unitary identity. These are unitary *amplitude* walks; no physical wave equation or measurement law is derived from their microscopic states.

### Coherence versus a 50/50 probability mixer

The coherent two-port benchmark is

    B = [[1,i],[i,1]] / √2,
    output = B diag(1, exp(i theta)) B (1,0)^T.

Its squared magnitudes are sin²(theta/2) and cos²(theta/2). Replacing each B by the nonnegative table of elementwise squared moduli sends the input to (1/2,1/2) independently of theta. For example, the output of the first coherent port is 0, 1/2, and 1 at relative phases 0, π/2, π, but always 1/2 for the table. The experiment checks all 25 phase values at 15° intervals. This is a mathematical interference benchmark with a stipulated squared-amplitude readout, not a derivation of the Born rule.

## 4. Maxwell benchmark

We included a separate source-free, periodic two-dimensional staggered TM_z finite-difference reference with E_z and H_x,H_y, following the Yee staggering idea. Unit vacuum parameters and dx=dy=1, dt=0.5; 64×64 grid, 240 steps.

The forward differences D⁺ and backward differences D⁻ are negative adjoints. H updates with the discrete curl of E, then E updates with the discrete curl of H. The magnetic divergence D⁺_x H_x+D⁺_y H_y is preserved by commuting differences. The invariant monitored is the **modified staggered energy**

    sum(E_n² + H_(n-1/2) · H_(n+1/2)).

It is not simply the instantaneous sum of components at mismatched time levels. For periodic conditions the curl/adjoint identities cancel the change between steps. The numerical max relative energy drift was 2.22e-16 and max magnetic-divergence residual 2.84e-16. This control implements one polarization sector of Maxwell's equations directly; it does not show that a density gas produces Maxwell's equations, photons, or the other polarization.

## 5. Packet and exterior-complex bridge

Iteration of the phase-preserving coin obeys

    C_alpha^m = P + alpha^m Q
    Tr(C_alpha^m) = Tr(P) + alpha^m Tr(Q).

In a two-term complex with matching odd-sector contrast trace, cancellation leaves Tr(P). A rank-one packet average gives one common contribution; the four- and six-direction moment projections have trace 3, so **they are not automatically rank-one arithmetic packets**. The differential Q onto its image satisfies Q C_alpha = alpha Q, a finite chain-map model with scalar action on the contrast image. A matrix R intertwining two projections also intertwines their coins with the same phase. The latter is a concrete refinement condition, not evidence that an arithmetic refinement satisfies it. The matched-trace identity still requires the correct odd-sector coefficients for the arithmetic complex. No physical-optical analogy supplies it.

The unit-phase result also delineates the arithmetic obstruction: |alpha|=1 implies |alpha^m|=1, whereas centered local arithmetic coefficients involve factors p^(-m/2). A single unit-modulus channel cannot supply those attenuating weights as its own scalar powers. This does not rule out a normalized compression, transverse density, or graded cancellation mechanism. Such a mechanism must recover both signed orientations, the existing packet weights, and the exterior comparison, without fitting independent arbitrary factors to each prime.

## 6. Reproduction and scope

- [Numerical results JSON](wave-geometry-results.json)
- [Independent exact controls](../scripts/check_wave_geometry_exact.py)
- [Numerical/Fourier/Maxwell controls](../scripts/check_wave_geometry.py)
- [Lean module](../Curvy/WaveGeometry.lean)

```sh
python3 scripts/check_wave_geometry_exact.py
OPENBLAS_NUM_THREADS=1 python3 scripts/check_wave_geometry.py --output /tmp/geometry.json --plot /tmp/geometry.png
lake build Curvy.WaveGeometry
lake env lean scripts/audit_wave_geometry.lean
lake env leanchecker -v Curvy.WaveGeometry
```

The optional numerical experiment requires NumPy (recorded in JSON); Matplotlib is only needed for a plot. The default exact control has no third-party Python dependency. All controls refuse optimized Python. The numerical matrix calculations use float64/complex128; exact finite algebra is checked separately.

### Next gates

1. Derive the angular error orders for the linear Fourier eigenbranch, with a spectral-gap and quantitative error argument; use an independently bounded interval or exact polynomial check instead of slopes alone.
2. Measure nonlinear six-velocity Boolean gas propagation through an ensemble-averaged pulse and finite-grid refinement; compare different chirality schedules, packing fractions and rounding. Extend quantum walk to boundary scattering and polarization; test reflection/absorption and detector calibration separately.
3. Extend the local Q-image chain map to a finite graph, realize its contrast sector with the required coefficient system, and prove that actual refinement maps and inverse returns satisfy the intertwining condition. Compare packet projection of rank one, moment projection of rank three, and the existing Frobenius branch. Derive (do not fit) the centered forward and backward arithmetic weights. Verify blank/asymmetric windows and real-place/pole terms against the exterior complex.

References: Hardy–de Pazzis–Pomeau (1976) https://doi.org/10.1103/PhysRevA.13.1949; Frisch–Hasslacher–Pomeau (1986) https://doi.org/10.1103/PhysRevLett.56.1505; Meyer (1996) https://arxiv.org/abs/quant-ph/9604003; Yee (1966) https://doi.org/10.1109/TAP.1966.1138693. These are context for the separate benchmarks, not evidence for a classical derivation of quantum mechanics.

## Verification receipt (2026-12-30)

- Exact parent checkout `9d10c4efa260fc30345821cfa1f897f80272ee71`; Lean 4.36.0 release commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`; pinned mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Restored the pinned cache: 9,117 artifacts decompressed.
- `lake env lean Curvy/WaveGeometry.lean` exited 0; `lake build Curvy.WaveGeometry` exited 0; `lake env lean scripts/audit_wave_geometry.lean` audited all 27 theorem declarations, with no axioms outside propext, Classical.choice and Quot.sound. Both Boolean collision theorems depend only on propext. `lake env leanchecker -v Curvy.WaveGeometry` exited 0.
- All 26 default Python control scripts and optimized-mode refusals passed. The unchanged exhaustive gluing control initially exceeded a 240-second timeout during cache restoration; isolated rerun subsequently exited 0, including the 488,518 six-label diagram controls, and its optimized refusal also passed. The optional NumPy/Matplotlib study, dependency-free exact check and optimized refusal passed.
- The root import and default exact control list were updated. A fresh full root Lake build, project-wide audit and replays of every preexisting module were not run in this checkpoint.
