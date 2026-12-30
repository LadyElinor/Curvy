# Emergent wave geometry III — coherent refinement and observed prime returns

Date: 2026-12-30 (Indianapolis). Parent: `f3480a8099cc104a9cfb35941344b3398a3448a5`. Separate experimental review, following [checkpoint II](wave-geometry.md). This construction is an algebraic inverse limit of packet-label complexes, with an observation model for arithmetic coefficients. It is not a derivation of electromagnetism, quantum measurement, the prime scale, or the zeta-zero spectrum from the lattice gas.

## 1. Actual chain groups and refinement

Over a characteristic-zero field K, let V be any K-module and Q a nonempty finite label set. Write

    C⁰_Q = V^Q
    μ_Q(f) = (1/|Q|) Σ_q f(q)
    c_Q(v)(q) = v
    C¹_Q = ker μ_Q
    d_Q = id − c_Q μ_Q : C⁰_Q → C¹_Q.

The other differentials are zero. The explicit splitting f ↦ (μ_Q f, d_Q f) has inverse (v,w) ↦ c_Q(v)+w. Consequently H⁰ is V and H¹ is zero: the differential is surjective, and its kernel consists exactly of constant label families. This is an actual submodule chain complex, not a subtraction of two ambient ranks.

Given an endomorphism T:V→V and contrast factor α, define

    E_Q f = c_Q T μ_Q(f) + α T_pointwise d_Q(f)
    O_Q w = α T_pointwise w.

Then d_Q E_Q=O_Q d_Q; in the splitting E_Q is conjugate to T⊕O_Q. For finite-dimensional V the resulting signed trace is exactly Tr(T), independent of α or Q. When T is unitary and |α|=1, the orthogonal common/contrast decomposition for the normalized label inner product is compatible with the previous phase coin. The Lean trace theorem itself is algebraic and assumes neither an inner product nor unitarity.

For regular refinement Q → Q×R, replication i(f)(q,r)=f(q) preserves mean, intertwines differentials, and intertwines both returns. Downward conditional mean π(g)(q)=μ_R(g(q,−)) preserves constants and mean, commutes with pointwise T and d, and πi=id. Replication composes under product reassociation. Over ℚ the common projection agrees with the existing Packet.average matrix. Uniform averaging over unequal-size fibers is **not** generally compatible; those need specified weights.

## 2. A global coherent complex

Let Q_n be a tower of finite nonempty labels and π_n : V^{Q_(n+1)}→V^{Q_n} preserve the mean and constant functions. The concrete ProductTower starts from any finite nonempty B and successively adjoins any nonempty finite fibers R_n:

    Q_0 = B, Q_(n+1) = Q_n × R_n, π_n = conditional mean.

Define C⁰_∞={f=(f_n) : π_n f_(n+1)=f_n for every n}, an actual submodule of the product. All its level means coincide. Its common map and contrast differential are defined using that shared mean; C¹_∞ is the kernel of that mean. The differential agrees levelwise with d_n, is surjective, and its kernel consists of coherent constant families. Thus the same common V survives across the entire tower.

When π_n commutes with the pointwise coefficient T (proved for ProductTower), phase returns E_∞, O_∞ act on coherent sections and are a chain map. The even return agrees with the levelwise even return. No topological completion, boundedness on the inverse limit, or trace of an infinite-dimensional operator is inferred. The signed trace is a finite-level receipt or a finite common-block trace, not a divergent trace of the ambient inverse limit.

## 3. Reversible shifts with decaying observed returns

We need to distinguish ordinary trace from an observed return. Let U_m on integer-site real amplitudes be the bilateral translation (U_m f)(j)=f(j+m). It has inverse U_−m and preserves the sum of squared amplitudes by permutation of integer sites. For 0<r<1 choose

    v_r(j) = sqrt(1−r²) r^j, j≥0; 0 otherwise.

This state is normalized in ℓ²(ℤ). For m≥0,

    <v_r,U_m v_r> = (1−r²) Σ_(j≥0) r^j r^(j+m) = r^m.

Reindexing gives the same coefficient for −m. Lean proves the actual integer-indexed HasSum, normalized-state HasSum, equality to the normalized overlap, shift inverse, squared-norm reindexing and both orientations. The strict first overlap is between 0 and 1. Hence decay in this matrix coefficient is not nonunitarity of U. The finite observation is Tr(P_v A) where (P_v)_ij=v_i v_j; it is not Tr(A). P_v is not an invariant subspace projector for the translation when 0<r<1; do not use it as the differential projection. The label averaging projection is separate and commutes with coefficient transport.

Exact finite periodic control: on N cyclic sites choose v_i proportional to r^i, i=0,…,N−1. For 0≤m<N the normalized overlap is

    c_N(m) = (r^m + r^(N−m))/(1+r^N)
    c_N(m) − r^m = r^(N−m)(1−r^(2m))/(1+r^N).

Splitting the finite sum at the wrap establishes the formula; exact rational tests evaluate it directly. For fixed m this error tends to zero as N→∞. There is no claim here of exact periodic-state refinement compatibility: N=2 and N=4 give different first overlaps. The compatible label tower uses a separate, fixed coefficient space; periodic-state truncations are approximation controls, not those refinement maps.

## 4. Curvy arithmetic receipts

Choose r_p=1/sqrt(p), **supplied by** the existing centered prime-power normalization. For m≥1 both oriented overlap coefficients are p^(−m/2). Lean compares them to LocalDilation.centeredFactor for u=p^m and u⁻¹ on the actual p-adic field. Let L=log p, t=mL. The odd-signed observed contribution is

    −L( <v_p,U_m v_p> g(t) + <v_p,U_−m v_p> g(−t) )
      = −L p^(−m/2) [g(t)+g(−t)].

There is no evenness hypothesis on g in the termwise comparison. The primitive length is L, not mL. This equals SpectralTests.packetTerm, Geometry.returnTerm at every residue level, and the oriented difference of Descent.forwardReturn and reverseReturn at s=1/2. Arbitrary finite power windows agree term by term.

For a finite set S of prime-power packets, take V=ℝ^S and T the diagonal matrix of these observed signed coefficients. The actual two-term signed trace equals the sum of Geometry.returnTerm over S for any finite nonempty Q and any α. This establishes a common-coefficient trace receipt into Curvy's existing arithmetic structures. Here T is a **weighted observation operator**, not the reversible physical U. The comparison does not determine the negative grading, arithmetic radii, primitive lengths, or prime indexing from the lattice.

Removing the nonzero centering factor algebraically restores the normalized forward PacketPrimeTrace.laplaceTerm for each packet. Its summed equality to −ζ′(s)/ζ(s) for Re(s)>1 is inherited from the existing hasSum_forward theorem, not a new analytic continuation.

For any supplied finite complex Frobenius matrix A, the trace of p^(−m/2) A^m equals p^(−m/2) Tr(A^m); the observed coefficient can therefore weight both scalar and nontrivial representation traces. The matrix/representation, its inverse orientation, local determinant and any global comparison of Frobenius representations are separate data. No identification with Curvy's separate Frobenius research branch is assumed or merged. The direct sum over packets introduces no term at a mixed-prime integer such as 6; an actual global Euler product and spectral object still require their own constructions.

## 5. Reproducibility and scope

- `Curvy/WaveRefinement.lean`: actual finite split complex, return, supertrace, replication and conditional mean.
- `Curvy/WaveGlobal.lean`: actual coherent complex, concrete regular product tower, global return and finite-level comparison.
- `Curvy/WaveMoments.lean`: integer-indexed normalized shift moments and finite observed trace.
- `Curvy/WaveArithmetic.lean`: p-adic, residue, exterior, finite global window, twisted moment and forward Laplace receipts.
- `scripts/check_wave_refinement.py`: 180 exact split/refinement/supertrace cases; 1,008 exact cyclic overlaps; 20 high-precision prime-power cases, asymmetric orientation, blank mixed-prime control, unequal-fiber counterexample, finite-cycle noncompatibility and optimization refusal. Included in default verification.
- `scripts/audit_wave_refinement.lean`: theorem-by-theorem axiom check.

## 6. Next gates

1. Establish a weighted Hilbert completion or a canonical restricted product, with summability and genuinely compatible operators; prove covariance of observers under any coefficient-space refinement rather than identify finite cyclic approximants with exact maps.
2. Construct prime and Frobenius data from independent arithmetic geometry, including genuine local determinant and inverse-orientation compatibility; compare to Curvy's existing Frobenius review without assuming its claims.
3. Compare an actual global regularized trace to Curvy's existing exterior formula, including archimedean terms, poles, multiplicities and support; retain the independent-prime-circle mismatch as a negative control.
4. Prove (or refute) the needed global spectral identification independently of prescribing prime coefficients. No claim of RH or a new photon model is warranted at this checkpoint.

Validation: Lean 4.36.0 and pinned mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`; targeted Lake build of all four modules passed. The 61 theorem declarations were individually axiom-audited (only propext, Classical.choice and Quot.sound, no sorryAx). All 27 default Python controls passed, with independent optimized-mode refusal checks. Kernel replay passed separately for all four new modules. The full root build and all-module replay were not rerun in this tranche.
