module

public import Curvy.PrimeOrders.SideBranches
public import Curvy.PrimeOrders.Height
import Mathlib.Tactic.FieldSimp

/-! # The isolated integral for a primitive integer sum

The largest site c is measured. Addition is used to determine the
local base displacement. The other two sites use the small coordinate
on the fourth-root cover. No transport or global height estimate is
assumed in the local evaluations.
-/

@[expose] public section
noncomputable section
namespace Curvy.PrimeOrders.LocalX
open ThreeSites Isolated

variable {p : ℕ} [Fact p.Prime]

def base (t : Triple) (p : ℕ) [Fact p.Prime] : PadicAlgCl p :=
  -(t.a : PadicAlgCl p) / t.b

theorem base_sum (t : Triple) :
    base t p - 1 = -(t.c : PadicAlgCl p)/t.b := by
  have hb : (t.b : PadicAlgCl p) ≠ 0 := by exact_mod_cast t.hb.ne'
  rw [base,div_sub_one hb,← t.add,Nat.cast_add]
  ring

theorem base_regular (t : Triple) : base t p ≠ 0 ∧ base t p ≠ 1 := by
  have ha : (t.a : PadicAlgCl p) ≠ 0 := by exact_mod_cast t.ha.ne'
  have hb : (t.b : PadicAlgCl p) ≠ 0 := by exact_mod_cast t.hb.ne'
  have hc : (t.c : PadicAlgCl p) ≠ 0 := by exact_mod_cast t.hc.ne'
  refine ⟨div_ne_zero (neg_ne_zero.mpr ha) hb,sub_ne_zero.mp ?_⟩
  rw [base_sum]
  exact div_ne_zero (neg_ne_zero.mpr hc) hb

private theorem other {a b : ℕ} (h : a.Coprime b) (ha : p ∣ a) :
    ‖(b : PadicAlgCl p)‖ = 1 :=
  unit_nat fun hb => (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,Fact.out,ha,hb⟩) h

theorem displacement (t : Triple) (hc : p ∣ t.c) :
    ‖base t p-1‖ = distance p (t.c.factorization p) := by
  rw [base_sum,norm_div,norm_neg,other t.cop_bc.symm hc,div_one,norm_nat p t.hc.ne']
  rfl

theorem side_displacement (t : Triple) {n : ℕ} (hs : n = t.a ∨ n = t.b) (hd : p ∣ n) :
    ‖base t p‖ = distance p (n.factorization p) ∨
    ‖(base t p)⁻¹‖ = distance p (n.factorization p) := by
  rcases hs with rfl|rfl
  · left
    rw [base,norm_div,norm_neg,other t.cop hd,div_one,norm_nat p t.ha.ne']
    rfl
  · right
    rw [base,inv_div,norm_div,norm_neg,other t.cop.symm hd,div_one,norm_nat p t.hb.ne']
    rfl

def twistRoot (p : ℕ) [Fact p.Prime] : PadicAlgCl p :=
  (IsAlgClosed.exists_pow_nat_eq (-1 : PadicAlgCl p) (by decide : 0 < 2)).choose

theorem twistRoot_sq (p : ℕ) [Fact p.Prime] : twistRoot p ^ 2 = -1 :=
  (IsAlgClosed.exists_pow_nat_eq (-1 : PadicAlgCl p) (by decide : 0 < 2)).choose_spec

/-- The term at c. The small primes retain their reference rate,
to be corrected separately in a global estimate. -/
def mainTerm (t : Triple) (p : ℕ) : ℝ :=
  if p < 5 then 0.10729*(t.c.factorization p)
  else if h : p.Prime then
    letI : Fact p.Prime := ⟨h⟩
    (∑ u ∈ fibre (twistRoot p) (base t p), test u) / 12
  else 0

/-- The two side terms use the same base as the measured site. -/
def sideTerm (t : Triple) (p : ℕ) : ℝ :=
  if p < 5 then 0
  else if h : p.Prime then
    letI : Fact p.Prime := ⟨h⟩
    sideAverage (twistRoot p) (base t p)
  else 0

omit [Fact p.Prime] in
theorem main_eq (t : Triple) (h : p.Prime) (hp : 5 ≤ p) (hs : 3 ≤ t.c.factorization p) :
    mainTerm t p = mean (t.c.factorization p) := by
  let _ : Fact p.Prime := ⟨h⟩
  have hd := (h.dvd_iff_one_le_factorization t.hc.ne').mpr (by omega)
  simp only [mainTerm,not_lt.mpr hp,h,↓reduceIte]
  exact average hp (twistRoot_sq p) hs (displacement t hd)

omit [Fact p.Prime] in
theorem side_eq (t : Triple) {n : ℕ} (hs : n = t.a ∨ n = t.b)
    (hf : Full 3 n) (hd : p ∈ n.primeFactors) :
    sideTerm t p = if 5 ≤ p ∧ n.factorization p = 3 then -1/8 else 0 := by
  have h := Nat.prime_of_mem_primeFactors hd
  let _ : Fact p.Prime := ⟨h⟩
  by_cases hp : p < 5
  · simp [sideTerm,hp,not_le.mpr hp]
  simp only [sideTerm,hp,h,↓reduceIte,le_of_not_gt hp,true_and]
  exact side_average (le_of_not_gt hp) (twistRoot_sq p) (hf p hd)
    (base_regular t).1 (base_regular t).2
    (side_displacement t hs (Nat.dvd_of_mem_primeFactors hd))

omit [Fact p.Prime] in
/-- The increment compares two actual primitive sums, at a common prime.
The remaining sites and prime supports need not agree. -/
theorem step_four_five (t t' : Triple) (hp' : p.Prime) (hp : 5 ≤ p)
    (h : t.c.factorization p = 4) (h' : t'.c.factorization p = 5) :
    0.123634815 * L p < (mainTerm t' p - mainTerm t p)*L p ∧
    (mainTerm t' p - mainTerm t p)*L p < 0.123634817 * L p := by
  have hl := Real.log_pos (show (1:ℝ) < p by exact_mod_cast hp'.one_lt)
  rw [main_eq t' hp' hp (by omega),main_eq t hp' hp (by omega),h,h']
  simp only [Nat.cast_ofNat]
  exact ⟨mul_lt_mul_of_pos_right four_to_five.1 hl,mul_lt_mul_of_pos_right four_to_five.2 hl⟩

omit [Fact p.Prime] in
theorem step_general (t t' : Triple) (h : p.Prime) (hp : 5 ≤ p)
    (hm : 3 ≤ t.c.factorization p)
    (he : t'.c.factorization p = t.c.factorization p + 1) :
    slope * L p < (mainTerm t' p - mainTerm t p)*L p := by
  have hl := Real.log_pos (show (1:ℝ) < p by exact_mod_cast h.one_lt)
  rw [main_eq t' h hp (by omega),main_eq t h hp hm,he,Nat.cast_add,Nat.cast_one]
  exact mul_lt_mul_of_pos_right (step (by exact_mod_cast hm)) hl

end Curvy.PrimeOrders.LocalX
end
