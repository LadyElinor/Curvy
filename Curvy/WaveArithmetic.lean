module

public import Curvy.WaveMoments
public import Curvy.WaveRefinement
public import Curvy.ResidueTransfer
public import Curvy.LocalDilation
public import Curvy.PacketPrimeTrace
public import Curvy.ExteriorReturns

/-! # Arithmetic receipts for observed phase returns

The prime scale is an input from the local arithmetic normalization. The
ordinary shift is reversible; the chosen unit state produces the damping.
The formula agrees with existing finite-place terms, not a new zero spectrum.
-/

@[expose] public noncomputable section

namespace Curvy.WaveArithmetic

open WaveMoments
open Complex

def radius (p : Nat.Primes) : ℝ := 1 / Real.sqrt p.val

theorem radius_pos (p : Nat.Primes) : 0 < radius p := by
  unfold radius
  have hp : 0 < (p.val : ℝ) := by exact_mod_cast p.property.pos
  exact one_div_pos.mpr (Real.sqrt_pos.2 hp)

theorem radius_lt_one (p : Nat.Primes) : radius p < 1 := by
  have h : (1 : ℝ) < p.val := by exact_mod_cast p.property.one_lt
  have hs : 1 < Real.sqrt (p.val : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) h
  exact (div_lt_one (by positivity)).2 hs

theorem radius_pow (p : Nat.Primes) (m : ℕ) :
    radius p ^ m = 1 / Real.sqrt ((p.val : ℝ)^m) := by
  have hp : 0 ≤ (p.val : ℝ) := by positivity
  have he : Real.sqrt ((p.val : ℝ)^m) = Real.sqrt p.val ^ m := by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), ← pow_mul, mul_comm,
      pow_mul, Real.sq_sqrt hp]
  simp [radius, he]

theorem centered_moments (p : Nat.Primes) (m : ℕ) :
    overlap (radius p) (m : ℤ) = 1 / Real.sqrt ((p.val : ℝ)^m) ∧
    overlap (radius p) (-(m : ℤ)) = 1 / Real.sqrt ((p.val : ℝ)^m) := by
  rw [overlap_forward _ (radius_pos p) (radius_lt_one p),
    overlap_reverse _ (radius_pos p) (radius_lt_one p), radius_pow]
  exact ⟨rfl, rfl⟩

theorem local_shells (p : ℕ) [Fact p.Prime] (m : ℕ) (hm : 0 < m) :
    let q : Nat.Primes := ⟨p, Fact.out⟩
    let u := (p : ℚ_[p]) ^ m
    overlap (radius q) (m : ℤ) = LocalDilation.centeredFactor u ∧
    overlap (radius q) (-(m : ℤ)) = LocalDilation.centeredFactor u⁻¹ := by
  dsimp only
  exact ⟨(centered_moments ⟨p, Fact.out⟩ m).1.trans
    (LocalDilation.prime_power_returns (p := p) m hm).1.2.symm,
    (centered_moments ⟨p, Fact.out⟩ m).2.trans
    (LocalDilation.prime_power_returns (p := p) m hm).2.2.symm⟩

/-- Orientation-sensitive coefficient. Primitive length is not multiplied by m. -/
def observedTerm (g : ℝ → ℝ) (r : Nat.Primes × ℕ) : ℝ :=
  let m := r.2+1
  let L := Real.log r.1.val
  let t := (m : ℝ) * L
  (-L) * (overlap (radius r.1) (m : ℤ) * g t +
    overlap (radius r.1) (-(m : ℤ)) * g (-t))

theorem observed_packet (g : ℝ → ℝ) (r : Nat.Primes × ℕ) :
    observedTerm g r = SpectralTests.packetTerm g r := by
  unfold observedTerm SpectralTests.packetTerm
  dsimp only
  rw [(centered_moments r.1 (r.2+1)).1, (centered_moments r.1 (r.2+1)).2]
  ring

theorem observed_residue (D : Contour.Packet → ℕ) (g : ℝ → ℝ) (r : Contour.Packet) :
    observedTerm g r = Geometry.returnTerm D g r := by
  rw [observed_packet, Geometry.return_eq]

theorem observed_exterior (D : Descent.Levels) (p : Nat.Primes) (g : ℝ → ℝ) (k : ℕ) :
    let t := Contour.time (p,k)
    Descent.forwardReturn D p (1/2) k * g t -
      Descent.reverseReturn D p (1/2) k * g (-t) = (observedTerm g (p,k) : ℂ) := by
  dsimp only
  rw [Descent.centered_returns, observed_residue (fun r => D r.1)]

/-- Arbitrary finite prime-power windows agree term by term. No mixed-prime
term is supplied by the direct sum. -/
theorem observed_window (D : Contour.Packet → ℕ) (g : ℝ → ℝ)
    (S : Finset (Nat.Primes × ℕ)) :
    ∑ r ∈ S, observedTerm g r = ∑ r ∈ S, Geometry.returnTerm D g r := by
  apply Finset.sum_congr rfl
  intro r _
  exact observed_residue D g r

/-- Removing the observation factor restores the existing forward Laplace term. -/
def uncenteredLaplace (s : ℂ) (r : Nat.Primes × ℕ) : ℂ :=
  let w : ℂ := overlap (radius r.1) ((r.2+1 : ℕ) : ℤ)
  let L : ℂ := Real.log r.1.val
  (L * w / w) * Complex.exp (-s * ((r.2+1 : ℕ) * L))

theorem uncentered_eq (s : ℂ) (r : Nat.Primes × ℕ) :
    uncenteredLaplace s r = PacketPrimeTrace.laplaceTerm s r := by
  have hw : overlap (radius r.1) ((r.2+1 : ℕ) : ℤ) ≠ 0 := by
    rw [overlap_forward _ (radius_pos r.1) (radius_lt_one r.1)]
    exact pow_ne_zero _ (radius_pos r.1).ne'
  have hc : (↑(overlap (radius r.1) ((r.2+1 : ℕ) : ℤ)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hw
  simp only [uncenteredLaplace, PacketPrimeTrace.laplaceTerm, mul_div_cancel_right₀ _ hc]

theorem uncentered_sum {s : ℂ} (hs : 1 < s.re) :
    HasSum (uncenteredLaplace s) (-deriv riemannZeta s / riemannZeta s) := by
  rw [show uncenteredLaplace s = PacketPrimeTrace.laplaceTerm s from funext (uncentered_eq s)]
  exact PacketPrimeTrace.hasSum_forward hs

/-- Global finite window as the common coefficient endomorphism.  The
labels can be refined independently of the prime-power window. -/
def windowOperator (g : ℝ → ℝ) (S : Finset Contour.Packet) :
    (S → ℝ) →ₗ[ℝ] (S → ℝ) := by
  classical
  exact (Matrix.diagonal (fun r : S => observedTerm g r.val)).toLin'

theorem arithmetic_supertrace (Q : Type*) [Fintype Q] [Nonempty Q]
    (D : Contour.Packet → ℕ) (g : ℝ → ℝ) (S : Finset Contour.Packet) (a : ℝ) :
    LinearMap.trace ℝ (Q → S → ℝ)
        (WaveRefinement.evenReturn ℝ Q (windowOperator g S) a) -
      LinearMap.trace ℝ (WaveRefinement.contrast (K := ℝ) (V := S → ℝ) Q)
        (WaveRefinement.oddReturn ℝ Q (windowOperator g S) a) =
        ∑ r : S, Geometry.returnTerm D g r.val := by
  classical
  rw [WaveRefinement.supertrace, windowOperator, Matrix.trace_toLin'_eq, Matrix.trace_diagonal]
  apply Finset.sum_congr rfl
  intro r _
  exact observed_residue D g r.val

/-- A supplied Frobenius matrix contributes its actual trace at each power;
the observation factor does not supply the representation itself. -/
theorem twisted_moment {I : Type*} [Fintype I] [DecidableEq I]
    (p : Nat.Primes) (A : Matrix I I ℂ) (m : ℕ) :
    ((↑(overlap (radius p) (m : ℤ)) : ℂ) • (A^m)).trace =
      (↑(1 / Real.sqrt ((p.val : ℝ)^m)) : ℂ) * (A^m).trace := by
  rw [(centered_moments p m).1, Matrix.trace_smul, smul_eq_mul]

end Curvy.WaveArithmetic
