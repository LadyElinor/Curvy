module

public import Curvy.PrimeOrders.FrobeniusSlots
public import Curvy.PrimeOrders.ExactFlag
public import Curvy.Companions.Reuse

/-!
# Joint first-order content and the companion determinant

For a positive integer n, measure the column (n, D n) by the reciprocal
of its p-adic sup norm. The additive error reaches norm one on some
consecutive integers up to p. The product over the primes dividing abc recovers
the least companion determinant times a squarefree correction. Each prime
is tested separately. The product formula here makes no assertion about
the existence or cost of a simultaneous adelic realization.
-/

@[expose] public section
noncomputable section
namespace Curvy.JetContent

open Curvy.PrimeOrders.LocalX Curvy.ThreeSites
variable {p n : ℕ} [Fact p.Prime]

open Periods in
/-- Derivative of a power with the bracket of p raised to that same power.
No compatibility assumption about separately chosen roots of other numbers. -/
theorem coherent_power (p : ℕ) [Fact p.Prime] (k : ℕ) :
    -δ p (bracket (p : O p) ^ (k+1)) = ((k : ℂ_[p]) + 1) * (p : ℂ_[p]) ^ k := by
  have hb := delta_xi p
  rw [ξ, map_sub, delta_p, zero_sub] at hb
  induction k with
  | zero => simpa only [Nat.zero_add, pow_one, Nat.cast_zero, zero_add, pow_zero, one_mul] using hb
  | succ k ih =>
    rw [pow_succ _ (k+1), delta_mul, map_pow, theta_bracket, map_natCast,
      neg_eq_iff_eq_neg.mp hb, neg_eq_iff_eq_neg.mp ih, Nat.cast_succ, pow_succ]
    ring

open Periods in
/-- The integral additive error is sharp on a primitive sum with height at most p.
If every unit step had strictly smaller error, ultrametricity would force
the coefficient at p to have norm below one. -/
theorem unit_defect (p : ℕ) [Fact p.Prime] :
    ∃ k : ℕ, 0 < k ∧ k < p ∧
      ‖D ((k : ℂ_[p]) + 1) - (D (k : ℂ_[p]) + D (1 : ℂ_[p]))‖ = 1 := by
  have hN (j : ℕ) : ‖(j : ℂ_[p])‖ ≤ 1 := by simpa using bounded (j : O p)
  by_contra! no
  have small (k : ℕ) (hk : 0 < k) (hle : k ≤ p) : ‖D (k : ℂ_[p])‖ < 1 := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hz : k = 0
      · subst k
        simp
      have a := ih (by omega) (by omega)
      have b := (sum_error (hN k) (show ‖(1 : ℂ_[p])‖ ≤ 1 by simp)).lt_of_ne
        (no k (by omega) (by omega))
      rw [D_one, add_zero] at b
      have h := (PadicComplex.isNonarchimedean p _ _).trans_lt (max_lt b a)
      rw [sub_add_cancel] at h
      rw [Nat.cast_succ]
      exact h
  have h := small p (Fact.out : p.Prime).pos le_rfl
  simp at h

/-- This norm makes sense for every coefficient system satisfying Curvy's laws. -/
def localContent (d : Coefficients p) (n : ℕ) : ℝ :=
  (max ‖(n : PadicAlgCl p)‖ ‖d.D n‖)⁻¹

def extra (p n : ℕ) : ℕ := if p ∣ n.factorization p then p else 1

/-- The exponent is m-1 except when p divides the positive multiplicity m. -/
theorem content_eq (d : Coefficients p) (hn : n ≠ 0) (hm : 0 < n.factorization p) :
    localContent d n = (p : ℝ) ^ (n.factorization p - 1) * (extra p n : ℝ) := by
  rw [localContent, d.norm_D, extra]
  split
  · rename_i he
    rw [max_eq_left (mul_le_of_le_one_right (norm_nonneg _) (d.divisible hn he)),
      norm_nat p hn, inv_inv, ← pow_succ, Nat.sub_add_cancel hm]
  · rename_i he
    rw [(d.leading_integer hn he).2,
      max_eq_right (le_mul_of_one_le_right (norm_nonneg _) (Coefficients.one_le p)),
      norm_nat p hn, mul_comm]
    change ((p : ℝ) * distance p (n.factorization p))⁻¹ = _
    rw [Coefficients.times_p hm, distance, inv_inv, Nat.cast_one, mul_one]

/-- Use the period-ring coefficient from Curvy. Composite indices are unused. -/
def jetMass (p n : ℕ) : ℝ :=
  if hp : p.Prime then
    letI : Fact p.Prime := ⟨hp⟩
    (max ‖(n : ℂ_[p])‖ ‖Periods.D (n : ℂ_[p])‖)⁻¹
  else 1

theorem jetMass_eq (p n : ℕ) [Fact p.Prime] :
    jetMass p n = localContent (Periods.coeffs p) n := by
  rw [jetMass, dite_eq_left (Fact.out : p.Prime), localContent,
    ← PadicComplex.coe_natCast (p := p) n, PadicComplex.norm_extends]
  rfl

theorem unit_content (d : Coefficients p) (hn : n ≠ 0) (hm : n.factorization p = 0) :
    localContent d n = 1 := by
  have he : p ∣ n.factorization p := hm.symm ▸ dvd_zero p
  rw [localContent, d.norm_D,
    max_eq_left (mul_le_of_le_one_right (norm_nonneg _) (d.divisible hn he)),
    norm_nat p hn, hm, pow_zero, inv_one, inv_one]

open Periods in
/-- At a balanced radius this reciprocal content is attained by Curvy's
two independent local readings, with their prescribed zero condition. -/
theorem sharp_at_root {t : ℂ_[p]} (hn : n ≠ 0) (ht : t^2 = (n : ℂ_[p])) :
    IsGreatest (products (n : ℂ_[p]) ‖t‖) (jetMass p n)⁻¹ := by
  have ht' : t ≠ 0 := by
    rintro rfl
    rw [zero_pow (by decide : 2 ≠ 0)] at ht
    exact (Nat.cast_ne_zero.mpr hn) ht.symm
  have h := norm_pos_iff.mpr ht'
  have he : ‖(n : ℂ_[p])‖ = ‖t‖^2 := by rw [← ht, norm_pow]
  have e : radius (n : ℂ_[p]) ‖t‖ = ‖t‖ := by
    rw [radius, he, pow_two, mul_div_cancel_right₀ _ h.ne', max_self]
  have a := sharp (n : ℂ_[p]) ht'
  rw [peak, e, ← he] at a
  rw [jetMass, dite_eq_left (Fact.out : p.Prime), inv_inv]
  exact a

theorem balanced_readings (p : ℕ) [Fact p.Prime] (hn : n ≠ 0) :
    ∃ t : ℂ_[p], t^2 = (n : ℂ_[p]) ∧
      IsGreatest (Periods.products (n : ℂ_[p]) ‖t‖) (jetMass p n)⁻¹ := by
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (n : ℂ_[p]) (by decide : 0 < 2)
  exact ⟨t, ht, sharp_at_root hn ht⟩

def correction (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, extra p n

theorem correction_eq (n : ℕ) :
    correction n = ∏ p ∈ n.primeFactors.filter (fun p => p ∣ n.factorization p), p := by
  simp only [correction, Finset.prod_filter, extra]

/-- Product of joint contents at all primes in the diagram. -/
def total (n : ℕ) : ℝ := ∏ p ∈ n.primeFactors, jetMass p n

theorem companion_product (t : Triple) :
    total t.N = (t.M : ℝ) * (correction t.N : ℝ) := by
  rw [total, Triple.repeats_product, correction, Nat.cast_prod, Nat.cast_prod,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro q hq
  have hp := Nat.prime_of_mem_primeFactors hq
  let _ : Fact q.Prime := ⟨hp⟩
  have hv := hp.factorization_pos_of_dvd t.hN.ne' (Nat.dvd_of_mem_primeFactors hq)
  rw [jetMass_eq, Nat.cast_pow]
  exact content_eq _ t.hN.ne' hv

theorem correction_pos (n : ℕ) : 0 < correction n := by
  rw [correction_eq]
  apply Finset.prod_pos
  intro q hq
  exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos

/-- The corrected product divided by ab is the least attainable gap. -/
theorem least_gap (t : Triple) :
    IsLeast {g : ℝ | ∃ x y : ℕ, t.transversal x y ∧ t.gap x y = g}
      (total t.N / (correction t.N : ℝ) / ((t.a : ℝ) * t.b)) := by
  have hc : (correction t.N : ℝ) ≠ 0 := by exact_mod_cast (correction_pos t.N).ne'
  rw [companion_product, mul_div_cancel_right₀ _ hc, ← t.step_eq]
  exact t.least_gap

open Finset in
/-- Uniform control of the correction by an arbitrarily small power of M.
Among primes with q dividing the multiplicity, those above k have at
least k repeated layers. The remaining primes divide k factorial. -/
theorem correction_dvd (t : Triple) (k : ℕ) :
    correction t.N ^ k ∣ k.factorial ^ k * t.M := by
  let S := t.N.primeFactors.filter (fun q => q ∣ t.N.factorization q)
  rw [correction_eq, ← prod_filter_mul_prod_filter_not (s := S) (fun q => q ≤ k), mul_pow]
  apply mul_dvd_mul
  · apply pow_dvd_pow_of_dvd
    refine (prod_dvd_prod_of_subset _ _ _ ?_).trans (Nat.prod_primeFactors_dvd k.factorial)
    intro q hq
    obtain ⟨hS, hqk⟩ := mem_filter.mp hq
    have hp := Nat.prime_of_mem_primeFactors (mem_filter.mp hS).1
    exact Nat.mem_primeFactors.mpr
      ⟨hp, Nat.dvd_factorial hp.pos hqk, (Nat.factorial_pos k).ne'⟩
  · rw [t.repeats_product, ← prod_pow]
    refine dvd_trans (prod_dvd_prod_of_dvd _ (fun q => q ^ (t.N.factorization q - 1)) ?_)
      (prod_dvd_prod_of_subset _ _ _ ((filter_subset _ S).trans (filter_subset _ _)))
    intro q hq
    obtain ⟨hS, hqk⟩ := mem_filter.mp hq
    obtain ⟨hd, hm⟩ := mem_filter.mp hS
    have hv := (Nat.prime_of_mem_primeFactors hd).factorization_pos_of_dvd t.hN.ne'
      (Nat.dvd_of_mem_primeFactors hd)
    have hle := Nat.le_of_dvd hv hm
    exact pow_dvd_pow _ (by omega)

theorem correction_bound (t : Triple) (k : ℕ) :
    correction t.N ^ k ≤ k.factorial ^ k * t.M :=
  Nat.le_of_dvd (Nat.mul_pos (pow_pos (Nat.factorial_pos k) _) t.M_pos) (correction_dvd t k)

/-- Taking kth roots for k positive gives M ≤ total ≤ k! M^(1 + 1/k).
The upper bound is in terms of M itself. It gives no independent control by D. -/
theorem sandwich (t : Triple) (k : ℕ) :
    (t.M : ℝ) ≤ total t.N ∧
    total t.N ^ k ≤ (k.factorial : ℝ)^k * (t.M : ℝ)^(k+1) := by
  rw [companion_product]
  constructor
  · exact le_mul_of_one_le_right (Nat.cast_nonneg _)
      (by exact_mod_cast (show 1 ≤ correction t.N from correction_pos _))
  · have h : (correction t.N : ℝ)^k ≤ (k.factorial : ℝ)^k * (t.M : ℝ) := by
      exact_mod_cast correction_bound t k
    rw [mul_pow, pow_succ]
    exact (mul_le_mul_of_nonneg_left h (pow_nonneg (Nat.cast_nonneg _) _)).trans_eq (by ring)

section Examples

private theorem check23 {i j : ℕ} (hi : i ≠ 0) (hj : j ≠ 0) :
    radical (2^i * 3^j) = 6 ∧
    correction (2^i * 3^j) = (if 2 ∣ i then 2 else 1) * (if 3 ∣ j then 3 else 1) := by
  have h2 : (2 : ℕ)^i ≠ 0 := by positivity
  have h3 : (3 : ℕ)^j ≠ 0 := by positivity
  have hs : Nat.primeFactors (2^i * 3^j) = {2,3} := by
    rw [Nat.primeFactors_mul h2 h3, Nat.primeFactors_prime_pow hi Nat.prime_two,
      Nat.primeFactors_prime_pow hj Nat.prime_three, Finset.singleton_union]
  rw [radical, correction, hs, Finset.prod_insert (by decide), Finset.prod_singleton,
    Finset.prod_insert (by decide), Finset.prod_singleton, extra, extra,
    Nat.factorization_mul h2 h3, Nat.prime_two.factorization_pow,
    Nat.prime_three.factorization_pow]
  norm_num [Finsupp.single_apply]

private def small : Triple := ⟨1, 3, 4, by decide, by decide, rfl, by decide⟩
private def larger : Triple := ⟨1, 8, 9, by decide, by decide, rfl, by decide⟩

/-- In 1 + 3 = 4 the prime 2 divides its own multiplicity. -/
theorem example_twelve : 12 / radical 12 = 2 ∧ correction 12 = 2 ∧ total 12 = 4 := by
  have hh := check23 (by decide : 2 ≠ 0) (by decide : 1 ≠ 0)
  norm_num at hh
  have h : 12 / radical 12 = 2 := by rw [hh.1]
  have e : correction 12 = 2 := hh.2
  refine ⟨h, e, ?_⟩
  change total small.N = _
  rw [companion_product]
  change ((12 / radical 12 : ℕ) : ℝ) * (correction 12 : ℝ) = _
  rw [h, e]
  norm_num

/-- In 1 + 8 = 9 neither 2 nor 3 divides its own multiplicity. -/
theorem example_seventy_two :
    72 / radical 72 = 12 ∧ correction 72 = 1 ∧ total 72 = 12 := by
  have hh := check23 (by decide : 3 ≠ 0) (by decide : 2 ≠ 0)
  norm_num at hh
  have h : 72 / radical 72 = 12 := by rw [hh.1]
  have e : correction 72 = 1 := hh.2
  refine ⟨h, e, ?_⟩
  change total larger.N = _
  rw [companion_product]
  change ((72 / radical 72 : ℕ) : ℝ) * (correction 72 : ℝ) = _
  rw [h, e]
  norm_num

end Examples

end Curvy.JetContent
end
