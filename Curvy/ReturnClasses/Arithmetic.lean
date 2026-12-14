module

public import Curvy.ReturnClasses.Family
public import Curvy.Companions.Cost

/-! # The mixed trace for an exact additive triple

At a prime dividing abc use the full valuation as raw depth. The operator
is defined before testing the determinant. Its trace pairing recovers both
the residual multiplicity and the divisibility test for companions.
-/

@[expose] public section
namespace Curvy.ReturnClasses
open ThreeSites
noncomputable section

private theorem prime_product_dvd {s : Finset ℕ} (d : ℕ → ℕ) (m : ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p) (hd : ∀ p ∈ s, p ^ d p ∣ m) :
    (∏ p ∈ s, p ^ d p) ∣ m := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s h ih =>
    simp only [Finset.forall_mem_insert] at hs hd
    rw [Finset.prod_insert h]
    refine Nat.Coprime.mul_dvd_of_dvd_of_dvd ?_ hd.1 (ih hs.2 hd.2)
    exact Nat.coprime_prod_right_iff.mpr fun q hq =>
      Nat.coprime_pow_primes _ _ hs.1 (hs.2 q hq) (fun e => h (e ▸ hq))

variable (t : Triple)

abbrev Place := ↥t.N.primeFactors

def places : Family (Place t) where
  p i := i.val
  depth i := t.N.factorization i.val - 1
  pos i := (Nat.prime_of_mem_primeFactors i.property).pos

theorem raw_depth (i : Place t) :
    (places t).depth i + 1 = t.N.factorization i.val :=
  Nat.sub_add_cancel ((Nat.prime_of_mem_primeFactors i.property).factorization_pos_of_dvd
    t.hN.ne' (Nat.dvd_of_mem_primeFactors i.property))

theorem class_order : Nat.card (places t).Cohomology = t.M := by
  rw [Family.size,t.repeats_product]
  exact Finset.prod_coe_sort t.N.primeFactors (fun p => p ^ (t.N.factorization p - 1))

theorem class_test {x y m : ℕ} (h : t.a*y = t.b*x + m) :
    (places t).obstruction (fun _ => t.b*x) (fun _ => t.a*y) = 0 ↔ t.reuses x y := by
  rw [Family.vanish,t.determinant_iff h,t.repeats_product]
  have test (i : Place t) :
      t.b*x ≡ t.a*y [MOD (places t).p i ^ (places t).depth i] ↔
        i.val ^ (t.N.factorization i.val - 1) ∣ m := by
    rw [h,Nat.modEq_iff_dvd' (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
    rfl
  constructor
  · intro ht
    exact prime_product_dvd _ _ (fun _ hi => Nat.prime_of_mem_primeFactors hi)
      fun p hp => (test ⟨p,hp⟩).mp (ht ⟨p,hp⟩)
  · intro hd i
    exact (test i).mpr (dvd_trans (Finset.dvd_prod_of_mem
      (fun p => p ^ (t.N.factorization p - 1)) i.property) hd)

/-- The unpaired trace sees exactly the radical, independent of the exponents. -/
theorem ordinary (u m : ℕ) :
    ((places t).tensor (fun _ => u) ^ (m+1)).trace ^ 2 =
      1 / ((t.D : ℝ)^(m+1)) := by
  rw [Family.tensor_trace,← Finset.prod_pow]
  have hd : (t.D : ℝ) = ∏ i : Place t, ((places t).p i : ℝ) := by
    rw [Triple.D,radical,Nat.cast_prod]
    exact (Finset.prod_coe_sort t.N.primeFactors (fun p => (p : ℝ))).symm
  rw [hd,← Finset.prod_pow,one_div,← Finset.prod_inv_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [div_pow,one_pow,Real.sq_sqrt (by positivity),one_div]

def score (u v : ℕ) := (places t).readout (fun _ => u) (fun _ => v)

theorem mass (u : ℕ) : score t u u = (t.M : ℝ) := by
  classical
  have h := ((places t).vanish (fun _ => u) (fun _ => u)).mpr fun _ => Nat.ModEq.refl _
  rw [score,Family.detect,ite_eq_left h,class_order]

theorem log_mass : Real.log (score t 0 0) = t.full - t.first := by
  rw [mass]
  exact t.log_repeats

theorem step_from_trace :
    score t 0 0 / ((t.a : ℝ)*t.b) = t.step := by rw [mass,t.step_eq]

/-- The two marks are the cross products, before taking any difference. -/
theorem scored_reuse {x y m : ℕ} (h : t.a*y = t.b*x + m) [Decidable (t.reuses x y)] :
    score t (t.b*x) (t.a*y) = if t.reuses x y then (t.M : ℝ) else 0 := by
  classical
  rw [score,Family.detect,class_order]
  exact if_congr (class_test t h) rfl rfl

theorem scored_determinant {x y m : ℕ} (h : t.a*y = t.b*x + m) :
    score t (t.b*x) (t.a*y) = if t.M ∣ m then (t.M : ℝ) else 0 := by
  classical
  rw [scored_reuse t h]
  exact if_congr (t.determinant_iff h) rfl rfl

theorem nonzero_iff {x y m : ℕ} (h : t.a*y = t.b*x + m) :
    score t (t.b*x) (t.a*y) ≠ 0 ↔ t.reuses x y := by
  classical
  rw [scored_reuse t h]
  have hm : (t.M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr t.M_pos.ne'
  split <;> simp_all

def signature (u v : ℕ) (m : ℕ) : ℝ × ℝ :=
  ((((places t).tensor (fun _ => u)) ^ (m+1)).trace,
   (((places t).tensor (fun _ => v)) ^ (m+1)).trace)

/-- Indistinguishable pairs occur already among oriented determinants in
the fundamental strip. One is a minimizing companion and the other fails. -/
theorem blind (hm : 1 < t.M) :
    ∃ x y r s : ℕ, 0 < x ∧ x ≤ t.a ∧ 0 < y ∧ 0 < r ∧ r ≤ t.a ∧ 0 < s ∧
      t.a*y = t.b*x+t.M ∧ t.a*s = t.b*r+1 ∧
      signature t (t.b*x) (t.a*y) = signature t (t.b*r) (t.a*s) ∧
      score t (t.b*x) (t.a*y) = (t.M : ℝ) ∧ score t (t.b*r) (t.a*s) = 0 := by
  obtain ⟨x,y,hx,hxa,hy,h⟩ := t.represent t.M t.M_pos
  obtain ⟨r,s,hr,hra,hs,g⟩ := t.represent 1 (by decide)
  refine ⟨x,y,r,s,hx,hxa,hy,hr,hra,hs,h,g,?_,?_,?_⟩
  · funext m
    simp only [signature,Family.tensor_trace]
  · rw [scored_determinant t h,ite_eq_left (dvd_refl _)]
  · rw [scored_determinant t g,ite_eq_right (fun h' => hm.not_ge (Nat.le_of_dvd (by decide) h'))]

end
end Curvy.ReturnClasses
