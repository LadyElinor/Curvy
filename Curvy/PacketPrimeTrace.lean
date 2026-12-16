module

public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.NumberTheory.LSeries.Injectivity
public import Mathlib.Data.Nat.Prime.Int

/-! # Laplace sum for the forward prime returns

A primitive period contributes its length log p at every positive multiple.
Mathlib's von Mangoldt series gives the value of the resulting sum throughout
the half-plane of absolute convergence.
-/

@[expose] public section

namespace Curvy.PacketPrimeTrace

/-- The second coordinate starts at zero and indexes the (k+1)-st return. -/
def primePower (r : Nat.Primes × ℕ) : ℕ := r.1.val ^ (r.2+1)

theorem primePower_injective : Function.Injective primePower := by
  rintro ⟨p,k⟩ ⟨q,j⟩ h
  obtain ⟨hp,hk⟩ := p.property.pow_inj' q.property (Nat.succ_ne_zero k) (Nat.succ_ne_zero j) h
  exact Prod.ext (Subtype.ext hp) (Nat.succ.inj hk)

theorem primePower_range {n : ℕ} : n ∈ Set.range primePower ↔ IsPrimePow n := by
  rw [isPrimePow_nat_iff]
  constructor
  · rintro ⟨⟨p,k⟩, rfl⟩
    exact ⟨p.val,k+1,p.property,Nat.succ_pos _,rfl⟩
  · rintro ⟨p,k,hp,hk,rfl⟩
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    exact ⟨(⟨p,hp⟩,j),rfl⟩

/-- The primitive period remains in the coefficient of every repetition. -/
noncomputable def laplaceTerm (s : ℂ) (r : Nat.Primes × ℕ) : ℂ :=
  let L : ℂ := Real.log (r.1.val : ℝ)
  L * Complex.exp (-s * ((r.2+1 : ℕ) * L))

open ArithmeticFunction

theorem laplaceTerm_eq (s : ℂ) (r : Nat.Primes × ℕ) :
    laplaceTerm s r = LSeries.term (fun n => (vonMangoldt n : ℂ)) s (primePower r) := by
  have hp := pow_ne_zero (r.2+1) r.1.property.ne_zero
  rw [primePower, LSeries.term_of_ne_zero hp, vonMangoldt_apply_pow (Nat.succ_ne_zero _),
    vonMangoldt_apply_prime r.1.property]
  have hz : ((r.1.val ^ (r.2+1) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  rw [Complex.cpow_def_of_ne_zero hz, ← Complex.natCast_log, Nat.cast_pow, Real.log_pow,
    Complex.ofReal_mul, Complex.ofReal_natCast, div_eq_mul_inv, ← Complex.exp_neg]
  dsimp only [laplaceTerm]
  rw [neg_mul, mul_comm s]

/-- The full forward return sum has the negative logarithmic derivative
of zeta as its Laplace transform for Re(s) > 1. -/
theorem hasSum_forward {s : ℂ} (hs : 1 < s.re) :
    HasSum (laplaceTerm s) (-deriv riemannZeta s / riemannZeta s) := by
  let f := LSeries.term (fun n => (vonMangoldt n : ℂ)) s
  have hh : HasSum f (LSeries (fun n => (vonMangoldt n : ℂ)) s) :=
    (LSeriesSummable_vonMangoldt hs).hasSum
  rw [LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs] at hh
  have hzero (n : ℕ) (hn : n ∉ Set.range primePower) : f n = 0 := by
    have hΛ := not_imp_not.mpr vonMangoldt_ne_zero_iff.mp (fun h => hn (primePower_range.mpr h))
    have hz : vonMangoldt n = 0 := not_ne_iff.mp hΛ
    simp [f, LSeries.term, hz]
  rw [show laplaceTerm s = f ∘ primePower from funext (laplaceTerm_eq s)]
  exact (primePower_injective.hasSum_iff hzero).mpr hh

theorem summable_norm_forward {s : ℂ} (hs : 1 < s.re) :
    Summable (fun r => ‖laplaceTerm s r‖) :=
  summable_norm_iff.mpr (hasSum_forward hs).summable

/-- Give each prime and each repetition its own complex multiplier. -/
noncomputable def weightedCoefficient (w : Nat.Primes × ℕ → ℂ) (n : ℕ) : ℂ :=
  Function.extend primePower w 0 n * (vonMangoldt n : ℂ)

theorem weighted_hasSum_iff (w : Nat.Primes × ℕ → ℂ) (s a : ℂ) :
    HasSum (fun r => w r * laplaceTerm s r) a ↔ LSeriesHasSum (weightedCoefficient w) s a := by
  let f := LSeries.term (weightedCoefficient w) s
  have hz (n : ℕ) (hn : n ∉ Set.range primePower) : f n = 0 := by
    have hn' : ¬ IsPrimePow n := fun h => hn (primePower_range.mpr h)
    have hΛ := not_ne_iff.mp (mt vonMangoldt_ne_zero_iff.mp hn')
    simp [f, weightedCoefficient, LSeries.term, hΛ]
  have hterm : (fun r => w r * laplaceTerm s r) = f ∘ primePower := by
    funext r
    have h : primePower r ≠ 0 := pow_ne_zero _ r.1.property.ne_zero
    simp only [f, Function.comp_apply, laplaceTerm_eq, LSeries.term_of_ne_zero h,
      weightedCoefficient, primePower_injective.extend_apply, mul_div_assoc]
  exact hterm ▸ primePower_injective.hasSum_iff hz

open Filter in
/-- Agreement with −ζ'/ζ on a real tail determines even independently
varying complex multipliers at every positive repetition. -/
theorem forward_weights_unique (w : Nat.Primes × ℕ → ℂ)
    (agrees : ∀ᶠ x : ℝ in atTop, HasSum (fun r => w r * laplaceTerm x r)
      (-deriv riemannZeta x / riemannZeta x)) :
    ∀ r, w r = 1 := by
  have hseries := agrees.mono (fun x hx => (weighted_hasSum_iff w x _).mp hx)
  obtain ⟨x,hx⟩ := hseries.exists
  have hw := hx.LSeriesSummable.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _)
  have hΛ := (LSeriesSummable_vonMangoldt (s := 2) (by norm_num)).abscissaOfAbsConv_le.trans_lt
    (EReal.coe_lt_top _)
  have he : (fun t : ℝ => LSeries (weightedCoefficient w) t) =ᶠ[atTop]
      (fun t => LSeries (fun n => (vonMangoldt n : ℂ)) t) := by
    filter_upwards [hseries, eventually_gt_atTop (1 : ℝ)] with t ht ht'
    exact ht.LSeries_eq.trans (LSeries_vonMangoldt_eq_deriv_riemannZeta_div ht').symm
  intro r
  have hn : primePower r ≠ 0 := pow_ne_zero _ r.1.property.ne_zero
  have h := LSeries.eq_of_LSeries_eventually_eq hw hΛ he hn
  change Function.extend primePower w 0 (primePower r) * (vonMangoldt (primePower r) : ℂ) = _ at h
  rw [primePower_injective.extend_apply] at h
  have hv : (vonMangoldt (primePower r) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (vonMangoldt_ne_zero_iff.mpr (primePower_range.mp ⟨r, rfl⟩))
  exact mul_right_cancel₀ hv (h.trans (one_mul _).symm)

end Curvy.PacketPrimeTrace
