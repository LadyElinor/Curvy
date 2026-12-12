module

public import Curvy.BranchObstruction

/-! # Fixed classes and return differences

The unrestricted kernel is nonzero. Nevertheless 1 − Tᵐ is bijective on it
for every nonzero signed repetition m. Thus fixed classes and coinvariants
detect only central values in this coefficient system.
-/

@[expose] public section

namespace Curvy.BranchSupport

open ReversibleQuotient

variable {I : Type*}

/-- The constant-in-the-shell-direction section in the reversible quotient. -/
def central (a : I → ℚ) : Stable I := (transient (forward I)).mkQ (a, 0)

theorem restriction_central (a : I → ℚ) : restriction I (central a) = a := rfl

theorem action_pow_mk (x : Sections I) (m : ℕ) :
    (action I ^ m) ((transient (forward I)).mkQ x) =
      (transient (forward I)).mkQ ((forward I ^ m) x) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', mul_apply_eq_comp]
    rfl

theorem action_pow_restrict (x : Stable I) (m : ℕ) :
    restriction I ((action I ^ m) x) = restriction I x := by
  obtain ⟨a, rfl⟩ := (transient (forward I)).mkQ_surjective x
  rw [action_pow_mk, restriction_apply, restriction_apply, pow_center]

theorem action_pow_central (a : I → ℚ) (m : ℕ) : (action I ^ m) (central a) = central a := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, ih]
    rfl

/-- A periodic tail in any one row must be zero, since that row ends. -/
theorem tail_vanish {a : ℕ → ℚ} {N m : ℕ} (hm : 0 < m)
    (ha : ∃ k, ∀ j ≥ k, a j = 0) (per : ∀ j ≥ N, a (j+m) = a j) :
    ∀ j ≥ N, a j = 0 := by
  obtain ⟨k, hk⟩ := ha
  intro j hj
  have aux (i : ℕ) : a (j+i*m) = a j := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, per _ (by omega), ih]
  exact (aux k).symm.trans (hk _ (le_trans (Nat.le_mul_of_pos_right k hm) (Nat.le_add_left _ _)))

/-- Every periodic class is represented by its central values alone.
This statement also covers infinitely many labels. -/
theorem periodic_iff (m : ℕ) (hm : 0 < m) (x : Stable I) :
    (action I ^ m) x = x ↔ x = central (restriction I x) := by
  constructor
  · obtain ⟨a, rfl⟩ := (transient (forward I)).mkQ_surjective x
    rw [action_pow_mk, restriction_apply]
    intro he
    have h := (Submodule.Quotient.eq (transient (forward I))
      (x := (forward I ^ m) a) (y := a)).mp he
    obtain ⟨N, hN⟩ := ((transient_iff _).mp h).2
    apply (Submodule.Quotient.eq (transient (forward I)) (x := a) (y := (a.1, 0))).mpr
    refine (transient_iff _).mpr ⟨sub_self _, N, ?_⟩
    intro h j hj
    have hp (k : ℕ) (hk : N ≤ k) : a.2.val h (k+m) = a.2.val h k := by
      rw [← pow_row]
      exact sub_eq_zero.mp (hN h k hk)
    change a.2.val h j - 0 = 0
    rw [sub_zero]
    exact tail_vanish hm (a.2.property h) hp j hj
  · intro he
    exact (congrArg (action I ^ m) he).trans ((action_pow_central _ _).trans he.symm)

/-- Finite tail summation in each row solves y − Fᵐy = x. No uniform
bound on the number of summands across different labels is needed. -/
theorem solve_rows (m : ℕ) (hm : 0 < m) (x : Sections I) (hx : x.1 = 0) :
    ∃ y : Sections I, y.1 = 0 ∧ y - (forward I ^ m) y = x := by
  choose n hn using x.2.property
  let b := fun h j => ∑ i ∈ Finset.range (n h), x.2.val h (j+i*m)
  have hb : b ∈ rows I := by
    intro h
    refine ⟨n h, fun j hj => Finset.sum_eq_zero ?_⟩
    exact fun i _ => hn h _ (by omega)
  let y : Sections I := (0, ⟨b, hb⟩)
  refine ⟨y, rfl, Prod.ext ?_ ?_⟩
  · change y.1 - ((forward I ^ m) y).1 = x.1
    rw [pow_center, sub_self, hx]
  · apply Subtype.ext
    funext h j
    change b h j - ((forward I ^ m) y).2.val h j = x.2.val h j
    rw [pow_row]
    change b h j - b h (j+m) = x.2.val h j
    have ht := Finset.sum_range_sub' (fun i => x.2.val h (j+i*m)) (n h)
    have hz := hn h (j+n h*m)
      (le_trans (Nat.le_mul_of_pos_right (n h) hm) (Nat.le_add_left _ _))
    simp only [hz, Nat.zero_mul, Nat.add_zero, sub_zero, Nat.succ_mul] at ht
    unfold b
    rw [← Finset.sum_sub_distrib]
    refine Eq.trans (Finset.sum_congr rfl ?_) ht
    intro i _
    rw [show j+m+i*m = j+(i*m+m) by omega]

/-- On the reversible quotient the image of the return difference is
precisely the kernel of restriction. -/
theorem difference_iff (m : ℕ) (hm : 0 < m) (x : Stable I) :
    (∃ y, restriction I y = 0 ∧ y - (action I ^ m) y = x) ↔ restriction I x = 0 := by
  constructor
  · rintro ⟨y, _, rfl⟩
    rw [map_sub, action_pow_restrict, sub_self]
  · obtain ⟨a, rfl⟩ := (transient (forward I)).mkQ_surjective x
    intro ha
    obtain ⟨b, hb, he⟩ := solve_rows m hm a ha
    exact ⟨(transient (forward I)).mkQ b, hb, by rw [action_pow_mk, ← map_sub, he]⟩

theorem unique_difference (m : ℕ) (hm : 0 < m) (x : Stable I) (hx : restriction I x = 0) :
    ∃! y, restriction I y = 0 ∧ y - (action I ^ m) y = x := by
  obtain ⟨y, hy, he⟩ := (difference_iff m hm x).2 hx
  refine ⟨y, ⟨hy, he⟩, ?_⟩
  rintro z ⟨hz, hz'⟩
  have hp : (action I ^ m) (z - y) = z - y := by
    rw [map_sub]
    have h₁ := sub_eq_iff_eq_add.mp hz'
    have h₂ := sub_eq_iff_eq_add.mp he
    calc
      _ = (x + (action I ^ m) z) - (x + (action I ^ m) y) := (add_sub_add_left_eq_sub _ _ _).symm
      _ = z - y := by rw [← h₁, ← h₂]
  have heq := (periodic_iff m hm _).1 hp
  rw [map_sub, hz, hy, sub_zero] at heq
  exact sub_eq_zero.mp (heq.trans (map_zero (transient (forward I)).mkQ))

/-- The same equation for the inverse power follows without an infinite sum. -/
theorem unique_inverse_difference (m : ℕ) (hm : 0 < m) (x : Stable I)
    (hx : restriction I x = 0) :
    ∃! y, restriction I y = 0 ∧ y - (action I ^ m).symm y = x := by
  have he (y : Stable I) : y - (action I ^ m).symm y = x ↔
      y - (action I ^ m) y = -((action I ^ m) x) := by
    rw [← (action I ^ m).injective.eq_iff, map_sub, LinearEquiv.apply_symm_apply,
      ← neg_inj (a := y - (action I ^ m) y), neg_sub, neg_neg]
  simp only [he]
  exact unique_difference m hm _ (by rw [map_neg, action_pow_restrict, hx, neg_zero])

end Curvy.BranchSupport
