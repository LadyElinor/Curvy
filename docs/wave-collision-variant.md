# Acoustic cluster isolation and an extended reversible triangular collision

Parent: PR #6 head `d6f197ffeaad75e5bb0f4c90e45ff6df9e0b8dfc` (2026-12-30). This checkpoint addresses the next gates in [matched refinement](wave-comparison.md). The analysis is about finite classical collision/streaming symbols, not quantum measurement, Maxwell emergence, arithmetic spectra, or a proof of a nonlinear hydrodynamic limit.

## 1. Separate collision sectors before streaming

Use a normalized unit directional vector d and diagonal V with entries v_j·d, where v_j are the unit square or triangular velocities. Let P be the real orthogonal projector on density and both momentum components; Q=I−P. Assume J is real symmetric with JP=P, QJQ=T, r=||T||₂<1, and ||J||₂=1. For the moment projection r=0; for the half-filled original six-channel Bernoulli Jacobian T=(5/8)Q, r=5/8. The new variant below has a negative quadrupole eigenvalue, but the same r=5/8. Set g=1−r>0.

For **dimensionless** lattice wave number k (physical k=K h when K is fixed), U(k)=exp(−ikV)J. Since ||V||₂≤1,

    ||U(k)−J||₂ ≤ |k|.

J is normal. For any eigenvalue z of U, the normal-matrix resolvent estimate implies dist(z,spectrum(J))≤|k|: if the distance is greater, use the Neumann series on zI−J to invert zI−U. Thus for k≥0 and k<g/2 the radius-k disk about 1 is disjoint from the union of radius-k disks about kinetic eigenvalues. Along the homotopy 0→k, a separating fixed contour (e.g. radius g/2 around 1) implies exactly three eigenvalues counted with algebraic multiplicity in the hydrodynamic disk. This is a **cluster** statement: the three conserved modes coincide at k=0.

For a hydrodynamic eigenvalue z, write its eigenvector as p+q with p=Pp, q=Qq. The kinetic block obeys ||QUQ−T||≤k, and its inverse resolvent obeys

    ||(zI_Q−QUQ)^−1||₂ ≤ 1/(g−2k).

Indeed |z−1|≤k and the distance from 1 to the kinetic spectrum of T is at least g, so the unperturbed resolvent plus a perturbation of norm at most k gives this bound. The projected equation is the Schur complement

    [PUP + PUQ (zI_Q−QUQ)^−1 QUP]p = z p.

Here p≠0 by invertibility of the kinetic resolvent. On the conserved sector, PUP=I_P−ikPVP+E with ||E||≤k²/2 by the scalar exponential remainder; ||PUQ||≤rk and ||QUP||≤k. Divide by k>0. Since −iPVP is normal and has eigenvalues 0, ±i/√2 (the first, second, and vanishing third directional moments of either stencil give this directly), the same resolvent argument yields

    dist((z−1)/k, {0, ±i/√2}) ≤ R(k),
    R(k)=k/2 + r k/(g−2k).

For **0 < k ≤ g/8**, R(k) ≤ 1/4 < 1/(2√2). Proof: k/2≤g/16 and k/(g−2k)≤1/4, so R(k)≤g/16+r/4≤1/4. Thus the three disks in the rescaled plane are disjoint.

To justify counting one root per disk (not just enclosure), set z=1+k w in the Schur determinant and divide the operator on P by k. Its entries extend analytically to k=0 since the kinetic resolvent is invertible near (k,w)=(0,w₀) and the projected block has the stated first derivative. The resulting determinant at k=0 is det(wI_P+iPVP), with three simple zeros w₀=0, ±i/√2. The analytic implicit function theorem gives exactly one nearby branch for sufficiently small k. Continuity and the disjoint-disk bound for 0<k≤g/8 preserve the counts. Therefore this interval certifies one shear and two sound branches, as well as separation from kinetic modes. For original and new half-filled triangular collisions it gives k≤3/64=.046875; for either pure projection k≤1/8. These conservative bounds need not be sharp. Coarser numerical sweeps still use eigenvector-overlap tracking, not this certificate.

This is a mathematical argument in the note. Lean checks the scalar radius inequality and finite collision/sector identities; it does **not** formalize the operator-norm, analytic determinant, branch-count or asymptotic analysis.

## 2. Leading attenuation coefficient (derivation)

For fixed d, normalize the acoustic eigenvector e in range(P) with PVP e=∓c e, c=1/√2. In channel coordinates it is e_j=(1∓√2 v_j·d)/√(2n). Let w=QV e and T=QJQ|_Q. Expanding the isolated branch z=1+k z₁+k² z₂+O(k³) and eigenvector e+k e₁+… gives

    z₁=±ic,
    Q e₁=−i(I_Q−T)^−1 w,
    z₂=−(1/2)<Ve,Ve>−<w,T(I_Q−T)^−1 w>.

The second-order projected equation paired with e eliminates the unknown P e₁ term; use PVP self-adjoint. In log z the coefficient is z₂−z₁²/2, and ||PVe||²=c², so

    −log|z| = k² [(1/2)||w||² + <w,T(I_Q−T)^−1 w>] + O(k⁴).

The even remainder order for real k follows from reality: U(−k)=conj(U(k)), and uniqueness of the analytic rescaled branch identifies z(−k)=conj(z(k)) for that analytic branch. No explicit remainder constant is claimed.

If w lies in an eigenspace of T with eigenvalue β, the leading coefficient reduces to

    A(d) = (1+β)/(2(1−β)) (mean_j (v_j·d)^4 − 1/4).

Indeed QVe=∓[(v_j·d)^2−1/2]/√n by the second and odd moments. For square directions the variance is (d_x²−d_y²)²/4; for six directions it is exactly 1/8 by fourth-moment geometry. For the six-channel lattice this quadratic mode has angular Fourier labels 2 and 4, not label 3. Thus **attenuation isotropy is exact at leading order** for the considered triangular symbols, while the amount of loss depends strongly on β. A physical attenuation rate at fixed K is −log|z|/h=A(d) K² h+O(h³), assuming h is sufficiently small for the expansion.

| Collision | Quadrupole β | A for triangular stencil |
|---|---:|---:|
| Pure projection (not a Boolean collision) | 0 | 1/16=.0625 |
| Original FHP-inspired table | 5/8 | 13/48=.270833… |
| Extended table below | −1/8 | 7/144=.048611… |

The extension reduces this leading coefficient by 82.05% versus original (ratio 7/39). This result does not mean there is no damping, nor does it imply the microscopic gas exactly follows the independent-site Jacobian. The scalar leapfrog reference is attenuation-free in the stable Fourier regime.

## 3. Reversible equal-moment extension

In cyclic channel order, add the following six triple transpositions to each chirality of the original table:

    11↔38, 13↔22, 19↔37, 25↔52, 26↔44, 41↔50.

Masks use bit j for occupancy of axial velocity j. Enumerating all 64 configurations by exact (mass, axial momentum x, axial momentum y) finds exactly these six remaining size-two nonzero-momentum equivalence classes; they were untouched by the old map. The transpositions are disjoint from each other and from the old pair/hole cycles and alternating triple swap. Each fixed-chirality map remains a permutation and its inverse uses opposite chirality. The periodic stream is a permutation of individual channels. The **schedule/draws of chirality would need to be known on reversal**; the stochastic marginalized process is not claimed to be invertible.

Independent finite controls verify 128 local conservation/inverse cases, rotation equivariance and exact conservation of the product-Bernoulli Jacobian at five fillings. The half-filled averaged derivative is the circulant matrix whose first row is (9,4,2,−5,2,4)/16, and

    J_ext = P − (1/8) R + (5/8) A,

where R is the rank-two quadrupole projector with circulant row (2,−1,−1,2,−1,−1)/6, and A is the rank-one alternating projector with row (1,−1,1,−1,1,−1)/6. The exact control checks orthogonal idempotents and their sum I; trace J_ext=27/8. The conserved, quadrupole and alternating eigenvalues are 1, −1/8 and 5/8 respectively. Negative quadrupole relaxation is allowed because the Jacobian acts on signed perturbations about the positive equilibrium, not directly on nonnegative particle counts.

Filling sensitivity (independent-site mean-field Jacobian, equal chirality weights):

| p | original quadrupole | extended quadrupole | alternating, both |
|---:|---:|---:|---:|
| .10/.90 | .7786 | .6814 | .9514 |
| .25/.75 | .6484375 | .2265625 | .7890625 |
| .50 | .625 | −.125 | .625 |

At near-empty and near-full fillings kinetic modes approach 1; the uniform half-filled gap/attenuation conclusion cannot be transferred to arbitrary density.

## 4. Numerical controls

Check cluster enclosures, counts and asymptotic coefficient estimates over 181 directions, four halvings of certified cutoff per model, and four models. Each observed rescaled root lies in its assigned disjoint disk. Finest observed coefficient errors are 1.34e-6 (square), 6.36e-7 (triangular projection), 3.14e-5 (original) and 5.23e-7 (extended). These are numerical controls, not proofs of bounds on remainder constants. Across all 2,896 angle/model/wavenumber combinations the disk counts passed.

At fixed physical wavelength 8, five spacings, 121 angular samples (same model as prior checkpoint):

| h | original speed spread | extended speed spread | original γ range | extended γ range |
|---:|---:|---:|---:|---:|
| 1 | 10.0104% | .57186% | .06325–.13550 | .02805–.03046 |
| .25 | .41488% | .005227% | .03751–.03982 | .00742–.00750 |
| .0625 | .002046% | .00002237% | .01036–.01041 | .001873–.001874 |

This extension improves the linear comparison under all tested spacings against the original six-channel table; it is also more isotropic than square HPP across the grids tested, but the pure triangular projector remains more isotropic. Neither geometric symmetry alone nor tuning a kinetic eigenvalue justifies a nonlinear continuum claim.

Direct Boolean controls reuse the PR #6 matched torus and physical wavelength, now with 16 replicas per case and **the same seed for the original and extended model at each geometry/direction** (common initial occupancies and chirality draws). Both use actual bit occupancy and streamed local table permutations. Bootstrap intervals are per model, not paired-difference confidence intervals. All replicas preserve the integer global mass and moment vector. Only two reciprocal directions are sampled, so do not infer a complete microscopic angular sweep.

| h | original speed, directions 1 / 2 | extended speed, directions 1 / 2 | original γ, directions 1 / 2 | extended γ, directions 1 / 2 |
|---:|---:|---:|---:|---:|
| 1.0104 | .870991 / .756392 | .696688 / .707285 | .043284 / .091240 | .012994 / .023522 |
| .5052 | .757938 / .738128 | .707457 / .710005 | .063156 / .049462 | .010813 / .012197 |
| .2526 | .724788 / .720488 | .706372 / .706806 | .035905 / .034591 | .006714 / .007166 |

At h=.2526 extended descriptive speed intervals [.70470,.70818] and [.70487,.70853] overlap c=.707107. Both extended attenuation intervals [.00570,.00766] and [.00557,.00840] are substantially below original [.03449,.03705] and [.03317,.03628]; no formal statistical significance test or broad hydrodynamic inference is intended. A coarse extended attenuation interval includes zero, consistent with the precision limit of that measurement. See [raw results](wave-collision-variant-results.json) for all confidence intervals, seeds, angular metrics and time series.

## 5. Reproduction and remaining gates

```sh
python3 scripts/check_wave_collision_variant_exact.py
OPENBLAS_NUM_THREADS=1 python3 scripts/check_wave_collision_variant.py --output /tmp/wave-collision-variant.json
lake build Curvy.WaveCollisionVariant
lake env lean scripts/audit_wave_collision_variant.lean
lake env leanchecker -v Curvy.WaveCollisionVariant
```

Next: independently verify the analytic argument, formalize the operator norm and Schur-complement steps (only finite algebra and the scalar radius bound currently in Lean), derive explicit higher-order dispersion/attenuation remainder bounds, test additional fillings/amplitudes and more reciprocal directions, and calibrate direct Boolean double-slit forcing and detector noise. Preserve the previous models rather than silently replacing them. No claim of microscopic continuum convergence, electromagnetic emergence, quantum probabilities or arithmetic spectral realization.

### Verification receipt

Lean 4.36.0 (release commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) with the previously pinned mathlib cache and the PR #6 WaveComparison object. Direct targeted `lean -o` elaboration exited 0; 14 theorem declarations were audited, with only propext, Classical.choice, Quot.sound (conservation and inverse theorems depend only on propext). An unused-binder linter warning does not affect verification. New exact and numerical Python controls, bytecode compilation, and both optimized-mode refusals passed. Numerical run used NumPy 2.3.5. The root import was added, but a root elaboration attempt was blocked by the absent pre-existing cached AbsoluteMoebius object. No clean full Lake build, project-wide default suite, or all-module replay is claimed. The mathematical derivation above is a reviewable argument, distinct from the checked finite Lean declarations.

The targeted kernel replay `leanchecker -v Curvy.WaveCollisionVariant` also exited 0. The scaled-coordinate normalization comment was clarified after compilation began; theorem declarations and proof terms were unchanged.
