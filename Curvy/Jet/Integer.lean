module

public import Curvy.Jet.Content

/-! # One integer coefficient at every finite place

For a positive n the period-ring coefficients Dₚ(n) determine one
integer class modulo n. Its representative here is the arithmetic
derivative. Unlike a norm, the class retains the leading residue.
-/

@[expose] public section
noncomputable section
namespace Curvy.JetContent

open PrimeOrders.LocalX Periods Finset
variable {p n h : ℕ} [Fact p.Prime]

def slope (n : ℕ) : ℕ := ∑ q ∈ n.primeFactors, n.factorization q * (n / q)

/-- The same integer h is used at every prime. -/
def matchesAt (p n h : ℕ) [Fact p.Prime] : Prop :=
  ‖(h : ℂ_[p]) - D (n : ℂ_[p])‖ ≤ ‖(n : ℂ_[p])‖

def matchesAll (n h : ℕ) : Prop := ∀ (p : ℕ) [Fact p.Prime], matchesAt p n h

theorem nat_bound (n : ℕ) : ‖(n : ℂ_[p])‖ ≤ 1 := by
  simpa using bounded (n : O p)

theorem nat_norm (p : ℕ) [Fact p.Prime] (hn : n ≠ 0) :
    ‖(n : ℂ_[p])‖ = ((p : ℝ)^n.factorization p)⁻¹ := by
  rw [← PadicComplex.coe_natCast, PadicComplex.norm_extends, norm_nat p hn]

/-- The principal part of the logarithmic coefficient is m/p. -/
theorem log_residue (p : ℕ) [Fact p.Prime] (hn : n ≠ 0) :
    ‖ℓ (n : ℂ_[p]) - (n.factorization p : ℂ_[p]) / p‖ ≤ 1 := by
  let d := coeffs p
  have hp : p.Prime := Fact.out
  have hp0 : (p : PadicAlgCl p) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpc : (p : ℂ_[p]) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hu := (d.nat (ordCompl[p] n)).log (unit_nat (Nat.not_dvd_ordCompl hp hn))
  have hw := d.power_error hp0 (n.factorization p)
  have hx := d.product _ _ (pow_ne_zero (n.factorization p) hp0)
    (show ((ordCompl[p] n : ℕ) : PadicAlgCl p) ≠ 0 by exact_mod_cast (Nat.ordCompl_pos p hn).ne')
  rw [← Nat.cast_pow, ← Nat.cast_mul, Nat.ordProj_mul_ordCompl_eq_self] at hx
  rw [← Nat.cast_pow] at hw
  have ha := plus hx (plus hw hu)
  have he : d.L p = (p : ℂ_[p])⁻¹ := by
    apply mul_left_cancel₀ hpc
    rw [d.prime, mul_inv_cancel₀ hpc]
  rw [he] at ha
  rw [← PadicComplex.coe_natCast (p := p) n, div_eq_mul_inv]
  change ‖d.L n - _‖ ≤ _
  convert ha using 2
  ring

private theorem other_term {q : ℕ} (hq : q ∈ n.primeFactors) (hne : q ≠ p) :
    ‖((n.factorization q * (n / q) : ℕ) : ℂ_[p])‖ ≤ ‖(n : ℂ_[p])‖ := by
  have hu : ‖(q : ℂ_[p])‖ = 1 := by
    rw [← PadicComplex.coe_natCast, PadicComplex.norm_extends]
    exact unit_nat (fun h => hne ((Nat.prime_dvd_prime_iff_eq
      (Fact.out : p.Prime) (Nat.prime_of_mem_primeFactors hq)).mp h).symm)
  rw [Nat.cast_mul, norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (nat_bound _)).trans
  rw [← one_mul ‖((n / q : ℕ) : ℂ_[p])‖, ← hu, ← norm_mul, ← Nat.cast_mul,
    Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hq)]

private theorem main_term (hn : n ≠ 0) (hd : p ∣ n) :
    ‖((n.factorization p * (n / p) : ℕ) : ℂ_[p]) - D (n : ℂ_[p])‖ ≤ ‖(n : ℂ_[p])‖ := by
  have hp : (p : ℂ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have he : ((n / p : ℕ) : ℂ_[p]) = n / (p : ℂ_[p]) := by
    rw [eq_div_iff hp, ← Nat.cast_mul, Nat.div_mul_cancel hd]
  rw [norm_sub_rev, Nat.cast_mul, he, D,
    mul_div_left_comm (n.factorization p : ℂ_[p]) (n : ℂ_[p]) (p : ℂ_[p]), ← mul_sub, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (log_residue p hn)

theorem slope_matches (hn : n ≠ 0) : matchesAll n (slope n) := by
  intro p hp
  unfold matchesAt
  by_cases hd : p ∣ n
  · have hm := Nat.mem_primeFactors.mpr ⟨hp.out, hd, hn⟩
    rw [slope, ← sum_erase_add _ _ hm, Nat.cast_add, add_sub_assoc]
    apply plus _ (main_term hn hd)
    rw [Nat.cast_sum]
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
    intro q hq
    exact other_term (mem_erase.mp hq).2 (mem_erase.mp hq).1
  · have hu : ‖(n : ℂ_[p])‖ = 1 := by
      rw [← PadicComplex.coe_natCast, PadicComplex.norm_extends, unit_nat hd]
    have hh := ((coeffs p).nat n).coeff
    change ‖D ((n : PadicAlgCl p) : ℂ_[p])‖ ≤ 1 at hh
    rw [PadicComplex.coe_natCast] at hh
    rw [sub_eq_add_neg, hu]
    exact plus (nat_bound _) (by rwa [norm_neg])

theorem dvd_iff_norms {x : ℕ} (hn : n ≠ 0) :
    n ∣ x ↔ ∀ (q : ℕ) [Fact q.Prime], ‖(x : ℂ_[q])‖ ≤ ‖(n : ℂ_[q])‖ := by
  constructor
  · rintro ⟨k, rfl⟩ q hq
    rw [Nat.cast_mul, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (nat_bound k)
  intro h
  by_cases hx : x = 0
  · rw [hx]; exact dvd_zero _
  apply (Nat.factorization_le_iff_dvd hn hx).mp
  intro q
  by_cases hq : q.Prime
  · let _ : Fact q.Prime := ⟨hq⟩
    have a := h q
    have hq1 : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
    rw [nat_norm q hx, nat_norm q hn, inv_le_inv₀ (by positivity) (by positivity),
      pow_le_pow_iff_right₀ hq1] at a
    exact a
  · rw [Nat.factorization_eq_zero_of_not_prime n hq]
    exact Nat.zero_le _

theorem modEq_iff_norms {x y : ℕ} (hn : n ≠ 0) :
    x ≡ y [MOD n] ↔
    ∀ (q : ℕ) [Fact q.Prime], ‖(x : ℂ_[q]) - (y : ℂ_[q])‖ ≤ ‖(n : ℂ_[q])‖ := by
  wlog h : y ≤ x generalizing x y
  · rw [Nat.ModEq.comm, this (le_of_not_ge h)]
    exact forall_congr' fun q => forall_congr' fun _ => by rw [norm_sub_rev]
  rw [Nat.ModEq.comm, Nat.modEq_iff_dvd' h, dvd_iff_norms hn]
  exact forall_congr' fun q => forall_congr' fun _ => by rw [Nat.cast_sub h]

theorem matches_iff (hn : n ≠ 0) :
    matchesAll n h ↔ h ≡ slope n [MOD n] := by
  rw [modEq_iff_norms hn]
  unfold matchesAll matchesAt
  refine forall_congr' fun q => forall_congr' fun hq => ?_
  have he := slope_matches hn q
  unfold matchesAt at he
  apply Periods.perturb
  rwa [sub_sub_sub_cancel_left]

/-- The representative obeys the product rule modulo the product. -/
theorem matched_mul {k j : ℕ} (a : matchesAll n h) (b : matchesAll k j) :
    matchesAll (n*k) (n*j + h*k) := by
  intro q hq
  unfold matchesAt
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
  have e := product_error (n : ℂ_[q]) (k : ℂ_[q])
  rw [norm_mul] at e
  have u := mul_le_mul_of_nonneg_left (b q) (norm_nonneg (n : ℂ_[q]))
  have v := mul_le_mul_of_nonneg_right (a q) (norm_nonneg (k : ℂ_[q]))
  rw [norm_mul]
  rw [← norm_mul] at u v
  convert plus (plus u v) (show ‖-(_ : ℂ_[q])‖ ≤ _ from (norm_neg _).le.trans e) using 2
  ring

theorem gcd_norm (p : ℕ) [Fact p.Prime] (hn : n ≠ 0) (h : ℕ) :
    ‖(n.gcd h : ℂ_[p])‖ = max ‖(n : ℂ_[p])‖ ‖(h : ℂ_[p])‖ := by
  by_cases hh : h = 0
  · simp [hh]
  have he := Nat.gcd_pos_of_pos_left h (Nat.pos_of_ne_zero hn)
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rw [nat_norm p he.ne', nat_norm p hn, nat_norm p hh, Nat.factorization_gcd hn hh,
    Finsupp.inf_apply]
  rcases le_total (n.factorization p) (h.factorization p) with ha|ha
  · rw [min_eq_left ha, max_eq_left]
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (pow_le_pow_right₀ hp.le ha)
  · rw [min_eq_right ha, max_eq_right]
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (pow_le_pow_right₀ hp.le ha)

theorem joint_norm (p : ℕ) [Fact p.Prime] (hn : n ≠ 0) (ha : matchesAll n h) :
    ‖(n.gcd h : ℂ_[p])‖ = max ‖(n : ℂ_[p])‖ ‖D (n : ℂ_[p])‖ := by
  rw [gcd_norm p hn]
  have e := ha p
  unfold matchesAt at e
  apply le_antisymm
  · exact max_le (le_max_left _ _) ((Periods.perturb (e.trans (le_max_left _ _))).mpr
      (le_max_right _ _))
  · exact max_le (le_max_left _ _) ((Periods.perturb (e.trans (le_max_left _ _))).mp
      (le_max_right _ _))

/-- The joint product is an ordinary gcd, for every global representative. -/
theorem total_gcd (hn : n ≠ 0) (ha : matchesAll n h) : total n = (n.gcd h : ℝ) := by
  have hg := (Nat.gcd_pos_of_pos_left h (Nat.pos_of_ne_zero hn)).ne'
  have e : n.gcd h = ∏ q ∈ n.primeFactors, q ^ (n.gcd h).factorization q := by
    refine (Nat.prod_primeFactors_pow_factorization hg).trans (prod_subset
      (Nat.primeFactors_mono (Nat.gcd_dvd_left _ _) hn) ?_)
    intro q hq hne
    have hnd : ¬ q ∣ n.gcd h := fun hd => hne
      (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq, hd, hg⟩)
    rw [Nat.factorization_eq_zero_of_not_dvd hnd, pow_zero]
  rw [total, e, Nat.cast_prod]
  apply prod_congr rfl
  intro q hq
  have hp := Nat.prime_of_mem_primeFactors hq
  let _ : Fact q.Prime := ⟨hp⟩
  rw [jetMass, dite_eq_left hp, ← joint_norm q hn ha, nat_norm q hg, inv_inv, Nat.cast_pow]

theorem total_mul {k : ℕ} (hn : n ≠ 0) (hk : k ≠ 0) (hc : n.Coprime k) :
    total (n*k) = total n * total k := by
  have a := slope_matches hn
  have b := slope_matches hk
  rw [total_gcd (mul_ne_zero hn hk) (matched_mul a b), total_gcd hn a, total_gcd hk b,
    Nat.gcd_comm (n*k), hc.gcd_mul, Nat.cast_mul, Nat.gcd_comm _ n, Nat.gcd_comm _ k,
    Nat.gcd_mul_left_add_right, hc.symm.gcd_mul_right_cancel_right,
    add_comm (n*slope k), mul_comm (slope n) k, Nat.gcd_mul_left_add_right,
    hc.gcd_mul_left_cancel_right]

end Curvy.JetContent
end
