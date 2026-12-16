module

public import Mathlib.Topology.LocallyConstant.Algebra
public import Mathlib.Topology.Algebra.Monoid.Defs
public import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring

/-! # A right zero contracts the continuous bar complex

Degree n uses locally constant rational functions on X × Mⁿ. Appending
the absorbing element gives a signed homotopy in every positive degree.
-/

@[expose] public section

namespace Curvy.AbsorbingDescent

universe u

open Finset

/-- A point and a string of arrows, with the last arrow on the right. -/
abbrev Strings (X M : Type u) : ℕ → Type _
  | 0 => X
  | n+1 => Strings X M n × M

@[reducible] instance stringsTopology (X M : Type u) [TopologicalSpace X] [TopologicalSpace M] :
    (n : ℕ) → TopologicalSpace (Strings X M n)
  | 0 => ‹TopologicalSpace X›
  | n+1 => @instTopologicalSpaceProd _ _ (stringsTopology X M n) _

variable {X M : Type u} [TopologicalSpace X] [TopologicalSpace M] [MonoidWithZero M]
  [ContinuousMul M]

abbrev Cochains (X M : Type u) [TopologicalSpace X] [TopologicalSpace M] (n : ℕ) :=
  LocallyConstant (Strings X M n) ℚ

/-- The first face acts on the point, interior faces compose arrows,
and the last face drops the last arrow. Indices above the last give that same face. -/
def face (act : C(X × M, X)) : (n i : ℕ) → Strings X M (n+1) → Strings X M n
  | 0, i, t => if i = 0 then act t else t.1
  | n+1, i, t => if i ≤ n then (face act n i t.1, t.2)
    else if i = n+1 then (t.1.1, t.1.2 * t.2) else t.1

theorem continuous_face (act : C(X × M, X)) (n i : ℕ) : Continuous (face act n i) := by
  induction n with
  | zero =>
    by_cases h : i = 0 <;> simp only [face, h, ite_true, ite_false]
    · exact act.continuous
    · exact continuous_fst
  | succ n ih =>
    by_cases h : i ≤ n
    · simp only [face, h, ite_true]
      exact (ih.comp continuous_fst).prodMk continuous_snd
    · by_cases h' : i = n+1
      · subst i
        simp only [face, h, ite_true, ite_false]
        exact (continuous_fst.comp continuous_fst).prodMk
          ((continuous_snd.comp continuous_fst).mul continuous_snd)
      · simp only [face, h, h', ite_false]
        exact continuous_fst

/-- The alternating face differential. -/
noncomputable def d (act : C(X × M, X)) (n : ℕ) (f : Cochains X M n) :
    Cochains X M (n+1) :=
  ∑ i ∈ range (n+2), ((-1 : ℚ)^i) • LocallyConstant.comap
    ⟨face act n i, continuous_face act n i⟩ f

theorem d_apply (act : C(X × M, X)) (n : ℕ) (f : Cochains X M n)
    (t : Strings X M (n+1)) :
    d act n f t = ∑ i ∈ range (n+2), (-1 : ℚ)^i * f (face act n i t) := by
  change LocallyConstant.evalₗ ℚ t _ = _
  rw [d, map_sum]
  rfl

/-- h here maps degree n+1 to degree n. -/
noncomputable def h (n : ℕ) (f : Cochains X M (n+1)) : Cochains X M n :=
  ((-1 : ℚ)^(n+1)) • LocallyConstant.comap
    ⟨fun x => (x, (0 : M)), continuous_id.prodMk continuous_const⟩ f

omit [ContinuousMul M] in
theorem h_apply (n : ℕ) (f : Cochains X M (n+1)) (x : Strings X M n) :
    h n f x = (-1 : ℚ)^(n+1) * f (x,0) := rfl

omit [ContinuousMul M] in
theorem face_last (act : C(X × M, X)) (n : ℕ) (t : Strings X M (n+1)) :
    face act n (n+1) t = t.1 := by
  cases n <;> simp [face, show ∀ n : ℕ, ¬ n+2 ≤ n by omega]

omit [ContinuousMul M] in
theorem face_append_zero (act : C(X × M, X)) (n i : ℕ) (hi : i ≤ n+1)
    (t : Strings X M (n+1)) :
    face act (n+1) i (t,0) = (face act n i t, 0) := by
  by_cases le : i ≤ n
  · simp only [face, le, ite_true]
  · have he : i = n+1 := by omega
    subst i
    rw [face_last]
    simp only [face, le, ite_false, ite_true, mul_zero]

/-- d h + h d = id on every positive degree. -/
theorem positive_homotopy (act : C(X × M, X)) (n : ℕ) (f : Cochains X M (n+1)) :
    d act n (h n f) + h (n+1) (d act (n+1) f) = f := by
  ext t
  change d act n (h n f) t + h (n+1) (d act (n+1) f) t = f t
  rw [d_apply, h_apply, d_apply, sum_range_succ (n := n+2)]
  have term (i : ℕ) (hi : i ∈ range (n+2)) :
      (-1 : ℚ)^i * f (face act (n+1) i (t,0)) =
      (-1 : ℚ)^i * f (face act n i t,0) := by
    rw [face_append_zero act n i (by have := mem_range.mp hi; omega)]
  rw [sum_congr rfl term, face_last]
  simp only [h_apply]
  rw [show (∑ i ∈ range (n+2), (-1 : ℚ)^i * ((-1 : ℚ)^(n+1) * f (face act n i t,0))) =
    (-1 : ℚ)^(n+1) * ∑ i ∈ range (n+2), (-1 : ℚ)^i * f (face act n i t,0) by
    rw [mul_sum]; apply sum_congr rfl; intro i _; ring]
  have sq : ((-1 : ℚ)^(n+2))^2 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  change _ + (-1 : ℚ)^(n+2) * (_ + (-1 : ℚ)^(n+2) * f t) = _
  rw [mul_add, ← mul_assoc _ _ (f t), ← pow_two, sq, one_mul, pow_succ (-1 : ℚ) (n+1)]
  ring

omit [ContinuousMul M] in
theorem face_pair (act : C(X × M, X))
    (assoc : ∀ x a b, act (act (x,a),b) = act (x,a*b))
    (n i j : ℕ) (hij : i ≤ j) (hj : j ≤ n+1) (t : Strings X M (n+2)) :
    face act n i (face act (n+1) (j+1) t) = face act n j (face act (n+1) i t) := by
  induction n generalizing i j with
  | zero =>
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · have := Nat.eq_zero_of_le_zero hij
      subst i
      simp [face, assoc]
    · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      all_goals simp [face]
  | succ n ih =>
    by_cases a : j ≤ n
    · have hi : i ≤ n := hij.trans a
      simp only [face, hi, a, show j+1 ≤ n+1 by omega, show i ≤ n+1 by omega, ite_true]
      exact congrArg (fun y => (y,t.2))
        (by simpa only [face, hi, ite_true] using ih i j hij (by omega) t.1)
    · by_cases b : j = n+1
      · subst j
        by_cases c : i ≤ n
        · simp [face, c, hij, show ¬n+2 ≤ n+1 by omega]
        · have he : i = n+1 := by omega
          subst i
          simp [face, mul_assoc]
      · have he : j = n+2 := by omega
        subst j
        rw [face_last, face_last]
        by_cases c : i ≤ n+1
        · simp [face, c]
        · have h : i = n+2 := by omega
          subst i
          rw [face_last]
          simp [face]

theorem positive_exact (act : C(X × M, X)) (n : ℕ) (f : Cochains X M (n+1))
    (closed : d act (n+1) f = 0) : d act n (h n f) = f := by
  have he := positive_homotopy act n f
  have zero : h (n+1) (0 : Cochains X M (n+2)) = 0 := by
    ext x
    exact mul_zero _
  simpa only [closed, zero, add_zero] using he

/-- At degree zero the homotopy subtracts evaluation at the zero arrow. -/
theorem degree_zero_homotopy (act : C(X × M, X)) (f : Cochains X M 0) (x : X) :
    h 0 (d act 0 f) x = f x - f (act (x,0)) := by
  rw [h_apply, d_apply]
  simp [sum_range_succ, face]
  ring

/-- A zero arrow with constant endpoint forces every closed function to be constant. -/
theorem degree_zero_iff (act : C(X × M, X)) (o : X) (hz : ∀ x, act (x,0) = o)
    (f : Cochains X M 0) :
    d act 0 f = 0 ↔ ∀ x : X, f x = f o := by
  constructor
  · intro closed x
    have he := degree_zero_homotopy act f x
    rw [closed, hz] at he
    exact sub_eq_zero.mp (by simpa [h] using he.symm)
  · intro hc
    ext t
    rw [d_apply]
    simp [sum_range_succ, face, hc (act t), hc t.1]
private theorem double_sum_zero (n : ℕ) (F : ℕ → ℕ → ℚ)
    (faces : ∀ i j, i ≤ j → j ≤ n+1 → F (j+1) i = F i j) :
    ∑ i ∈ range (n+3), ∑ j ∈ range (n+2), (-1 : ℚ)^i * ((-1)^j * F i j) = 0 := by
  let t := (range (n+3)) ×ˢ (range (n+2))
  let term : ℕ × ℕ → ℚ := fun x => (-1)^x.1 * ((-1)^x.2 * F x.1 x.2)
  let swap : ℕ × ℕ → ℕ × ℕ := fun x =>
    if x.1 ≤ x.2 then (x.2+1, x.1) else (x.2, x.1-1)
  change ∑ i ∈ range (n+3), ∑ j ∈ range (n+2), term (i,j) = _
  rw [← sum_product']
  change ∑ x ∈ t, term x = _
  apply sum_involution (fun x _ => swap x)
  · rintro ⟨i,j⟩ hm
    obtain ⟨hi,hj⟩ := mem_product.mp hm
    simp only [mem_range] at hi hj
    by_cases h : i ≤ j
    · simpa only [term, swap, h, ite_true, pow_succ, faces i j h (by omega)] using
        (by ring : (-1 : ℚ)^i * ((-1)^j * F i j) +
          ((-1)^j * (-1)) * ((-1)^i * F i j) = 0)
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
      have le : j ≤ k := by omega
      simp only [term, swap, h, ite_false, Nat.succ_sub_one, pow_succ,
        faces j k le (by omega)]
      ring
  · rintro ⟨i,j⟩ _ _
    by_cases h : i ≤ j <;> simp [swap, h, Prod.ext_iff] <;> omega
  · rintro ⟨i,j⟩ hm
    simp only [t, mem_product, mem_range] at hm ⊢
    by_cases h : i ≤ j <;> simp only [swap, h, ite_true, ite_false] <;> omega
  · rintro ⟨i,j⟩ _
    by_cases h : i ≤ j
    · simp [swap, h, show ¬j+1 ≤ i by omega]
    · simp [swap, h, show j ≤ i-1 by omega, show i-1+1=i by omega]

/-- Face cancellation makes successive differentials compose to zero for
a continuous associative right action. -/
theorem d_squared (act : C(X × M, X)) (assoc : ∀ x a b, act (act (x,a),b) = act (x,a*b))
    (n : ℕ) (f : Cochains X M n) : d act (n+1) (d act n f) = 0 := by
  ext t
  change d act (n+1) (d act n f) t = 0
  rw [d_apply act (n+1) _ t]
  simp_rw [d_apply act n f, mul_sum]
  apply double_sum_zero n (fun i j => f (face act n j (face act (n+1) i t)))
  intro i j hij hj
  rw [face_pair act assoc n i j hij hj]

end Curvy.AbsorbingDescent
