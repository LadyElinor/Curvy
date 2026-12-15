module

public import Curvy.PrimeOrders.Flags
public import Mathlib.NumberTheory.Padics.Complex

/-! # Root lifting near the unit in the algebraic closure of ℚₚ

Splitting the monic polynomial supplies a nearby root. At the primes
used here, squaring and cubing preserve distances inside a unit disc.
No splitting over the residue field of ℚₚ is required.
-/

@[expose] public section
noncomputable section
namespace Curvy.PrimeOrders.LocalX
open Polynomial Finset

variable {p : ℕ} [Fact p.Prime]

theorem norm_nat (p : ℕ) [Fact p.Prime] {a : ℕ} (ha : a ≠ 0) :
    ‖(a : PadicAlgCl p)‖ = ((p:ℝ)^a.factorization p)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)),PadicAlgCl.norm_extends,
    Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast ha),Padic.valuation_natCast,
    zpow_neg,zpow_natCast,Nat.factorization_def (pp:=Fact.out)]

theorem unit_nat {a : ℕ} (ha : ¬p ∣ a) :
    ‖(a : PadicAlgCl p)‖ = 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)),PadicAlgCl.norm_extends,
    Padic.norm_natCast_eq_one_iff]
  exact (Nat.Prime.coprime_iff_not_dvd Fact.out).mpr ha

theorem unit_two (hp : 5 ≤ p) : ‖(2 : PadicAlgCl p)‖ = 1 := by
  simpa using (unit_nat (p:=p) (a:=2) fun h =>
    (by omega : ¬p ≤ 2) (Nat.le_of_dvd (by decide) h))

theorem unit_three (hp : 5 ≤ p) : ‖(3 : PadicAlgCl p)‖ = 1 := by
  simpa using (unit_nat (p:=p) (a:=3) fun h =>
    (by omega : ¬p ≤ 3) (Nat.le_of_dvd (by decide) h))

variable {x y b : PadicAlgCl p}

theorem perturb (hx : ‖x‖ = 1) (h : ‖y-x‖ < 1) : ‖y‖ = 1 := by
  have e := IsNonarchimedean.add_eq_max_of_ne norm_neg (PadicAlgCl.isNonarchimedean p)
    (show ‖y-x‖ ≠ ‖x‖ by rw [hx]; exact h.ne)
  rwa [sub_add_cancel,hx,max_eq_right h.le] at e

theorem near_unit (h : ‖x-1‖ < 1) : ‖x‖ = 1 := perturb (norm_one) h

theorem plus_unit (h : ‖x‖ < 1) : ‖1+x‖ = 1 :=
  near_unit (by simpa using h)

theorem minus_unit (h : ‖x‖ < 1) : ‖1-x‖ = 1 :=
  near_unit (by simpa using h)

theorem square (hp : 5 ≤ p) (h : ‖x-1‖ < 1) : ‖x^2-1‖ = ‖x-1‖ := by
  have hu : ‖x+1‖ = 1 := perturb (unit_two hp) (by rwa [show x+1-2 = x-1 by ring])
  rw [show x^2-1 = (x-1)*(x+1) by ring,norm_mul,hu,mul_one]

theorem fourth (hp : 5 ≤ p) (h : ‖x-1‖ < 1) : ‖x^4-1‖ = ‖x-1‖ := by
  rw [show 4 = 2*2 by decide,pow_mul,square hp (by rwa [square hp h]),square hp h]

theorem cube (hp : 5 ≤ p) (hx : ‖x‖ = 1) (h : ‖y-x‖ < 1) :
    ‖y^3-x^3‖ = ‖y-x‖ := by
  have hl : ‖y+2*x‖ ≤ 1 := by
    refine (PadicAlgCl.isNonarchimedean p _ _).trans ?_
    rw [norm_mul,unit_two hp,hx,perturb hx h]
    norm_num
  have hu : ‖y^2+y*x+x^2‖ = 1 := by
    apply perturb (x:=3*x^2) (by rw [norm_mul,unit_three hp,norm_pow,hx];norm_num)
    rw [show y^2+y*x+x^2-3*x^2 = (y-x)*(y+2*x) by ring,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hl).trans_lt h
  rw [show y^3-x^3 = (y-x)*(y^2+y*x+x^2) by ring,norm_mul,hu,mul_one]

private theorem simple {n : ℕ} (hn : 0 < n) (hb : b ≠ 0) :
    (nthRoots n b).Nodup :=
  nodup_roots (separable_X_pow_sub_C b (by exact_mod_cast hn.ne') hb)

theorem count {n : ℕ} (hn : 0 < n) (hb : b ≠ 0) :
    (nthRootsFinset n b).card = n := by
  classical
  rw [nthRootsFinset_def,Multiset.toFinset_card_of_nodup (simple hn hb),nthRoots,
    ← (IsAlgClosed.splits _).natDegree_eq_card_roots,natDegree_X_pow_sub_C]

/-- Existence follows by evaluating the split polynomial at one. -/
theorem lift_one {n : ℕ} (hn : 0 < n) (h : ‖b-1‖ < 1) :
    ∃ r : PadicAlgCl p, r^n = b ∧ ‖r-1‖ < 1 := by
  classical
  have hb : b ≠ 0 := norm_ne_zero_iff.mp (by rw [near_unit h]; norm_num)
  have he : 1-b = ∏ r ∈ nthRootsFinset n b, (1-r) := by
    rw [nthRootsFinset_def,← Multiset.toFinset_eq (simple hn hb)]
    have ht := (IsAlgClosed.splits _).eval_eq_prod_roots_of_monic
      (monic_X_pow_sub_C b hn.ne') 1
    simp only [eval_sub,eval_pow,eval_X,one_pow,eval_C] at ht
    exact ht
  by_contra! ha
  rw [norm_sub_rev,he,norm_prod] at h
  exact h.not_ge (one_le_prod₀ fun r hr => by
    rw [norm_sub_rev]
    exact ha r ((mem_nthRootsFinset hn b).mp hr))

theorem lift_four (hp : 5 ≤ p) (h : ‖b-1‖ < 1) :
    ∃ r : PadicAlgCl p, r^4 = b ∧ ‖r-1‖ = ‖b-1‖ := by
  obtain ⟨r,hr,hr'⟩ := lift_one (by decide : 0 < 4) h
  exact ⟨r,hr,by rw [← fourth hp hr',hr]⟩

theorem lift_cube (hp : 5 ≤ p) (h : ‖b-1‖ < 1) :
    ∃ r : PadicAlgCl p, r^3 = b ∧ ‖r-1‖ = ‖b-1‖ := by
  obtain ⟨r,hr,hr'⟩ := lift_one (by decide : 0 < 3) h
  exact ⟨r,hr,by rw [← cube hp norm_one hr',hr,one_pow]⟩

end Curvy.PrimeOrders.LocalX
end
