module

public import Curvy.ArithmeticWindows
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.Analysis.Real.Sqrt

/-! # Local dilation factors at a finite prime

Compute the centered fixed-point factor on each nonunit shell of ℚₚ.
The integral in Connes's local trace theorem additionally uses the shell's
multiplicative Haar measure.
-/

@[expose] public section

namespace Curvy.LocalDilation

variable {p : ℕ} [hp : Fact p.Prime]

/-- The fixed-point denominator on any nonunit shell of the completed local field. -/
theorem norm_one_sub {u : ℚ_[p]} (hu : ‖u‖ ≠ 1) :
    ‖1 - u‖ = max 1 ‖u‖ := by
  have hne : ‖(1 : ℚ_[p])‖ ≠ ‖-u‖ := by simpa only [norm_one, norm_neg] using hu.symm
  simpa only [sub_eq_add_neg, norm_one, norm_neg] using Padic.add_eq_max_of_ne hne

/-- The square-root centered local integrand. -/
noncomputable def centeredFactor (u : ℚ_[p]) : ℝ := Real.sqrt ‖u‖ / ‖1 - u‖

/-- Evaluate both the inverse denominator and the centered integrand on both shells,
including all unit multiples. -/
theorem shell_factors (m : ℕ) (hm : 0 < m) (u : ℚ_[p]) :
    (‖u‖ = ((p : ℝ) ^ m)⁻¹ →
      (‖1 - u‖)⁻¹ = 1 ∧ centeredFactor u = 1 / Real.sqrt ((p : ℝ) ^ m)) ∧
    (‖u‖ = (p : ℝ) ^ m →
      (‖1 - u‖)⁻¹ = ((p : ℝ) ^ m)⁻¹ ∧ centeredFactor u = 1 / Real.sqrt ((p : ℝ) ^ m)) := by
  let q := (p : ℝ) ^ m
  have hq : 1 < q := one_lt_pow₀ (by exact_mod_cast hp.out.one_lt : 1 < (p : ℝ)) hm.ne'
  have hpos : 0 < q := zero_lt_one.trans hq
  constructor
  · intro hu
    have hsmall : ‖u‖ < 1 := hu.trans_lt (inv_lt_one_of_one_lt₀ hq)
    have hden : ‖1 - u‖ = 1 := (norm_one_sub hsmall.ne).trans (max_eq_left hsmall.le)
    simp only [hden, inv_one, centeredFactor, hu, Real.sqrt_inv, div_one, one_div, true_and]
  · intro hu
    have hlarge : 1 < ‖u‖ := hq.trans_eq hu.symm
    have hden : ‖1 - u‖ = q :=
      (norm_one_sub hlarge.ne').trans ((max_eq_right hlarge.le).trans hu)
    refine ⟨congrArg Inv.inv hden, ?_⟩
    change Real.sqrt ‖u‖ / ‖1 - u‖ = 1 / Real.sqrt q
    rw [hden, hu, div_eq_mul_inv]
    apply (eq_div_iff (Real.sqrt_pos.2 hpos).ne').2
    rw [mul_right_comm, Real.mul_self_sqrt hpos.le, mul_inv_cancel₀ hpos.ne']

/-- In particular, these are the factors for the prime multiplier and its inverse at iterate m. -/
theorem prime_power_returns (m : ℕ) (hm : 0 < m) :
    let u := (p : ℚ_[p]) ^ m
    ((‖1 - u‖)⁻¹ = 1 ∧ centeredFactor u = 1 / Real.sqrt ((p : ℝ) ^ m)) ∧
    ((‖1 - u⁻¹‖)⁻¹ = ((p : ℝ) ^ m)⁻¹ ∧
      centeredFactor u⁻¹ = 1 / Real.sqrt ((p : ℝ) ^ m)) := by
  dsimp only
  have hpow : ‖(p : ℚ_[p]) ^ m‖ = ((p : ℝ) ^ m)⁻¹ := by
    rw [norm_pow, Padic.norm_p, inv_pow]
  have hinv : ‖((p : ℚ_[p]) ^ m)⁻¹‖ = (p : ℝ) ^ m := by rw [norm_inv, hpow, inv_inv]
  exact ⟨(shell_factors m hm _).1 hpow, (shell_factors m hm _).2 hinv⟩

/-- The even zero-side coefficient equals the centered positive-return factor
times the signed primitive length for both orientations. -/
theorem prime_weight_eq_dilation (m : ℕ) (hm : 0 < m) :
    centeredPrimeWeight (p ^ m) =
      -2 * Real.log (p : ℝ) * centeredFactor ((p : ℚ_[p]) ^ m) := by
  rw [centeredPrimeWeight_prime_pow (⟨p, hp.out⟩ : Nat.Primes) hm,
    (prime_power_returns (p := p) m hm).1.2, one_div, div_eq_mul_inv]


/-- Points whose return displacement lies in the closed ball of radius p⁻ⁿ. -/
def fixedTube (u : ℚ_[p]) (n : ℕ) : Set ℚ_[p] :=
  {x | ‖x - u * x‖ ≤ ((p : ℝ) ^ n)⁻¹}

/-- The forward multiplier pᵐ leaves the depth-n tube equal to the depth-n ball.
The inverse multiplier shrinks it to the ball of depth n+m. -/
theorem fixedTube_prime_power (m n : ℕ) (hm : 0 < m) :
    fixedTube ((p : ℚ_[p]) ^ m) n = {x | ‖x‖ ≤ ((p : ℝ) ^ n)⁻¹} ∧
    fixedTube (((p : ℚ_[p]) ^ m)⁻¹) n = {x | ‖x‖ ≤ ((p : ℝ) ^ (n + m))⁻¹} := by
  let u : ℚ_[p] := (p : ℚ_[p]) ^ m
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp.out.pos
  have hden := prime_power_returns (p := p) m hm
  have hf : ‖1 - u‖ = 1 := by simpa using congrArg Inv.inv hden.1.1
  have hb : ‖1 - u⁻¹‖ = (p : ℝ) ^ m := by simpa using congrArg Inv.inv hden.2.1
  change fixedTube u n = _ ∧ fixedTube u⁻¹ n = _
  constructor
  · ext x
    change ‖x - u * x‖ ≤ _ ↔ _
    rw [show x - u * x = (1 - u) * x by ring, norm_mul, hf, one_mul]
    rfl
  · ext x
    change ‖x - u⁻¹ * x‖ ≤ _ ↔ ‖x‖ ≤ _
    rw [show x - u⁻¹ * x = (1 - u⁻¹) * x by ring, norm_mul, hb, mul_comm,
      ← le_div_iff₀ (pow_pos hp' m), pow_add, mul_inv, div_eq_mul_inv]

open Filter in
/-- A finite nonzero density relative to dyadic ball sizes forces the depth-shift
ratio. The existence of the density for an ambient trace is an external hypothesis. -/
theorem tubeRatio_of_density (w : ℕ → ℝ) {c : ℝ} (hc : c ≠ 0)
    (h : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ n * w n) atTop (nhds c)) (m : ℕ) :
    Tendsto (fun n ↦ w (n + m) / w n) atTop (nhds (((2 : ℝ) ^ m)⁻¹)) := by
  have hshift : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (n + m) * w (n + m)) atTop (nhds c) :=
    h.comp (tendsto_add_atTop_nat m)
  have hlim := (hshift.div h hc).const_mul (((2 : ℝ) ^ m)⁻¹)
  rw [div_self hc, mul_one] at hlim
  refine hlim.congr (fun n ↦ ?_)
  change ((2 : ℝ) ^ m)⁻¹ * (2 ^ (n + m) * w (n + m) / (2 ^ n * w n)) = _
  rw [pow_add, mul_assoc, mul_div_mul_left _ _ (pow_ne_zero n (by norm_num : (2 : ℝ) ≠ 0)),
    ← mul_div_assoc, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero m (by norm_num : (2 : ℝ) ≠ 0)),
    one_mul]

end Curvy.LocalDilation
