module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

namespace Curvy.FiniteProbabilityGluing

open scoped BigOperators

variable {A B C : Type} [Fintype A] [Fintype C] [DecidableEq B]

/-- Push forward a finite rational table along a restriction map. -/
def marginal (p : A → B) (f : A → ℚ) (b : B) : ℚ :=
  ∑ a, if p a = b then f a else 0

theorem marginal_nonneg (p : A → B) (f : A → ℚ)
    (hf : ∀ a, 0 ≤ f a) (b : B) : 0 ≤ marginal p f b := by
  unfold marginal
  exact Finset.sum_nonneg (fun a _ => by split <;> simp_all)

theorem cell_zero_of_marginal_zero (p : A → B) (f : A → ℚ)
    (hf : ∀ a, 0 ≤ f a) (a : A) (hz : marginal p f (p a) = 0) :
    f a = 0 := by
  unfold marginal at hz
  have h := (Finset.sum_eq_zero_iff_of_nonneg
    (fun x (_ : x ∈ (Finset.univ : Finset A)) => show
      0 ≤ (if p x = p a then f x else 0) by split <;> simp_all)).mp hz
  simpa using h a (Finset.mem_univ a)

/-- Conditional product on the common overlap. Incompatible pairs have weight
zero; rational division by zero is zero (the zero-mass fibre). -/
def join (p : A → B) (r : C → B) (f : A → ℚ) (g : C → ℚ)
    (m : B → ℚ) (a : A) (c : C) : ℚ :=
  if p a = r c then f a * g c / m (p a) else 0

omit [Fintype C] in
theorem join_nonneg (p : A → B) (r : C → B) (f : A → ℚ) (g : C → ℚ)
    (m : B → ℚ) (hf : ∀ a, 0 ≤ f a) (hg : ∀ c, 0 ≤ g c)
    (hm : ∀ b, marginal p f b = m b) (a : A) (c : C) :
    0 ≤ join p r f g m a c := by
  unfold join
  split
  · exact div_nonneg (mul_nonneg (hf a) (hg c))
      (hm (p a) ▸ marginal_nonneg p f hf (p a))
  · exact le_refl 0

omit [Fintype A] [Fintype C] in
theorem join_zero_fibre (p : A → B) (r : C → B) (f : A → ℚ) (g : C → ℚ)
    (m : B → ℚ) (a : A) (c : C) (hz : m (p a) = 0) :
    join p r f g m a c = 0 := by
  simp [join, hz]

theorem join_left (p : A → B) (r : C → B) (f : A → ℚ) (g : C → ℚ)
    (m : B → ℚ) (hf : ∀ a, 0 ≤ f a)
    (hm : ∀ b, marginal p f b = m b) (hn : ∀ b, marginal r g b = m b)
    (a : A) : ∑ c, join p r f g m a c = f a := by
  by_cases hz : m (p a) = 0
  · have ha : f a = 0 := cell_zero_of_marginal_zero p f hf a ((hm (p a)).trans hz)
    simp [join, hz, ha]
  · calc
      ∑ c, join p r f g m a c =
          ∑ c, (f a / m (p a)) * (if r c = p a then g c else 0) := by
            apply Finset.sum_congr rfl
            intro c _
            by_cases h : r c = p a
            · simp [join, h]
              ring
            · simp [join, h, Ne.symm h]
      _ = f a / m (p a) * marginal r g (p a) := by
            rw [marginal, Finset.mul_sum]
      _ = f a := by rw [hn, div_mul_cancel₀ _ hz]

theorem join_right (p : A → B) (r : C → B) (f : A → ℚ) (g : C → ℚ)
    (m : B → ℚ) (hg : ∀ c, 0 ≤ g c)
    (hm : ∀ b, marginal p f b = m b) (hn : ∀ b, marginal r g b = m b)
    (c : C) : ∑ a, join p r f g m a c = g c := by
  by_cases hz : m (r c) = 0
  · have hc : g c = 0 := cell_zero_of_marginal_zero r g hg c ((hn (r c)).trans hz)
    simp [join, hc]
  · calc
      ∑ a, join p r f g m a c =
          ∑ a, (if p a = r c then f a else 0) * (g c / m (r c)) := by
            apply Finset.sum_congr rfl
            intro a _
            by_cases h : p a = r c
            · simp [join, h]
              ring
            · simp [join, h]
      _ = marginal p f (r c) * (g c / m (r c)) := by
            rw [marginal, Finset.sum_mul]
      _ = g c := by rw [hm, ← mul_div_assoc, mul_div_cancel_left₀ _ hz]

theorem join_normalized (p : A → B) (r : C → B) (f : A → ℚ) (g : C → ℚ)
    (m : B → ℚ) (hf : ∀ a, 0 ≤ f a)
    (hm : ∀ b, marginal p f b = m b) (hn : ∀ b, marginal r g b = m b)
    (hf1 : ∑ a, f a = 1) : ∑ a, ∑ c, join p r f g m a c = 1 := by
  simpa only [join_left p r f g m hf hm hn] using hf1

/-- A common nonnegative overlap marginal suffices for a normalized extension
supported on compatible pairs. This holds for arbitrary finite restriction maps,
not only coordinate projections. -/
theorem exists_join (p : A → B) (r : C → B) (f : A → ℚ) (g : C → ℚ)
    (m : B → ℚ) (hf : ∀ a, 0 ≤ f a) (hg : ∀ c, 0 ≤ g c)
    (hm : ∀ b, marginal p f b = m b) (hn : ∀ b, marginal r g b = m b)
    (hf1 : ∑ a, f a = 1) :
    ∃ j : A → C → ℚ, (∀ a c, 0 ≤ j a c) ∧
      (∀ a c, p a ≠ r c → j a c = 0) ∧
      (∀ a, ∑ c, j a c = f a) ∧ (∀ c, ∑ a, j a c = g c) ∧
      (∑ a, ∑ c, j a c = 1) := by
  refine ⟨join p r f g m, join_nonneg p r f g m hf hg hm, ?_,
    join_left p r f g m hf hm hn, join_right p r f g m hg hm hn,
    join_normalized p r f g m hf hm hn hf1⟩
  intro a c h
  simp [join, h]

/-- Compatibility of pushforwards is also necessary for a joint table
supported on the fibre product. No sign hypothesis is needed here. -/
theorem marginal_eq_of_joint (p : A → B) (r : C → B) (f : A → ℚ) (g : C → ℚ)
    (j : A → C → ℚ) (hs : ∀ a c, p a ≠ r c → j a c = 0)
    (hl : ∀ a, (∑ c, j a c) = f a) (hr : ∀ c, (∑ a, j a c) = g c)
    (b : B) : marginal p f b = marginal r g b := by
  classical
  calc
    marginal p f b = ∑ a, ∑ c, if p a = b then j a c else 0 := by
      unfold marginal
      apply Finset.sum_congr rfl
      intro a _
      by_cases h : p a = b
      · simp [h, hl]
      · simp [h]
    _ = ∑ a, ∑ c, if r c = b then j a c else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro c _
      by_cases h : p a = r c
      · rw [h]
      · simp [hs a c h]
    _ = ∑ c, ∑ a, if r c = b then j a c else 0 := Finset.sum_comm
    _ = marginal r g b := by
      unfold marginal
      apply Finset.sum_congr rfl
      intro c _
      by_cases h : r c = b
      · simp [h, hr]
      · simp [h]

/-- Every old observable (not just the immediate separator) retains its
law after attaching a compatible table. This is the inductive leaf step. -/
theorem join_preserves_left_view {D : Type} [DecidableEq D]
    (p : A → B) (r : C → B) (f : A → ℚ) (g : C → ℚ)
    (m : B → ℚ) (hf : ∀ a, 0 ≤ f a)
    (hm : ∀ b, marginal p f b = m b) (hn : ∀ b, marginal r g b = m b)
    (v : A → D) (d : D) :
    (∑ a, ∑ c, if v a = d then join p r f g m a c else 0) = marginal v f d := by
  unfold marginal
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : v a = d
  · simp only [h, ite_true, join_left p r f g m hf hm hn]
  · simp [h]

/-- For a *pair* of finite normalized nonnegative laws the common marginal
condition is both necessary and sufficient for a positive compatible joint.
This is not the assertion for an arbitrary cyclic cover. -/
theorem exists_join_iff (p : A → B) (r : C → B) (f : A → ℚ) (g : C → ℚ)
    (hf : ∀ a, 0 ≤ f a) (hg : ∀ c, 0 ≤ g c) (hf1 : ∑ a, f a = 1) :
    (∃ j : A → C → ℚ, (∀ a c, 0 ≤ j a c) ∧
      (∀ a c, p a ≠ r c → j a c = 0) ∧
      (∀ a, ∑ c, j a c = f a) ∧ (∀ c, ∑ a, j a c = g c) ∧
      (∑ a, ∑ c, j a c = 1)) ↔
    (∀ b, marginal p f b = marginal r g b) := by
  constructor
  · rintro ⟨j, _, hs, hl, hr, _⟩
    exact marginal_eq_of_joint p r f g j hs hl hr
  · intro h
    exact exists_join p r f g (marginal p f) hf hg (fun _ => rfl)
      (fun b => (h b).symm) hf1

end Curvy.FiniteProbabilityGluing
