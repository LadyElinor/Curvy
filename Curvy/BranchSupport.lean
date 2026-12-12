module

public import Curvy.ReversibleQuotient
public import Mathlib.LinearAlgebra.Trace

/-! # Branch coefficients with a separate depth at each label

A coefficient has a central value a(h) at each label. Its deviation on shell
j is s(h,j), eventually zero in each row h. Uniform support in j is an extra
condition. The arithmetic realization of these rows is given in the proof note.
-/

@[expose] public section

namespace Curvy.BranchSupport

open ReversibleQuotient

variable (I : Type*)

/-- Each row is finitely supported. There is no common bound in the definition. -/
def rows : Submodule ℚ (I → ℕ → ℚ) where
  carrier := {s | ∀ h, ∃ N, ∀ j ≥ N, s h j = 0}
  zero_mem' := fun _ => ⟨0, fun _ _ => rfl⟩
  add_mem' := by
    intro a b ha hb h
    obtain ⟨m, hm⟩ := ha h
    obtain ⟨n, hn⟩ := hb h
    exact ⟨max m n, fun j hj => by
      simp [hm j ((le_max_left _ _).trans hj), hn j ((le_max_right _ _).trans hj)]⟩
  smul_mem' := by
    intro a b hb h
    obtain ⟨n, hn⟩ := hb h
    exact ⟨n, fun j hj => by simp [hn j hj]⟩

abbrev Sections := (I → ℚ) × ↥(rows I)

/-- Pullback by doubling sends shell j+1 to shell j. -/
def forward : Module.End ℚ (Sections I) where
  toFun x := (x.1, ⟨fun h j => x.2.val h (j+1), by
    intro h
    obtain ⟨n, hn⟩ := x.2.property h
    exact ⟨n, fun j hj => hn (j+1) (by omega)⟩⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Extension by zero on the first shell has deviation −a(h) there.
It shifts all previous deviations one shell deeper. -/
def reverse : Module.End ℚ (Sections I) where
  toFun x := (x.1, ⟨fun h j => Nat.casesOn j (-x.1 h) (x.2.val h), by
    intro h
    obtain ⟨n, hn⟩ := x.2.property h
    refine ⟨n+1, ?_⟩
    rintro (_ | j) hj
    · omega
    · exact hn j (by omega)⟩)
  map_add' x y := by
    refine Prod.ext rfl ?_
    apply Subtype.ext
    funext h j
    cases j with
    | zero => exact neg_add _ _
    | succ => rfl
  map_smul' c x := by
    refine Prod.ext rfl ?_
    apply Subtype.ext
    funext h j
    cases j with
    | zero => exact (smul_neg c (x.1 h)).symm
    | succ => rfl

variable {I}

theorem forward_reverse (x : Sections I) : forward I (reverse I x) = x := rfl

theorem reverse_forward (x : Sections I) (h : I) :
    (reverse I (forward I x)).1 = x.1 ∧
    (reverse I (forward I x)).2.val h 0 = -x.1 h ∧
    ∀ j, (reverse I (forward I x)).2.val h (j+1) = x.2.val h (j+1) :=
  ⟨rfl, rfl, fun _ => rfl⟩

theorem pow_center (x : Sections I) (n : ℕ) : ((forward I ^ n) x).1 = x.1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact ih

theorem pow_row (x : Sections I) (n : ℕ) (h : I) (j : ℕ) :
    ((forward I ^ n) x).2.val h j = x.2.val h (j+n) := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp]
    change ((forward I ^ n) x).2.val h (j+1) = _
    rw [ih, show j+1+n = j+(n+1) by omega]

/-- A single forward exponent must kill the entire vector, including every row. -/
theorem transient_iff (x : Sections I) :
    x ∈ transient (forward I) ↔ x.1 = 0 ∧ ∃ N, ∀ h j, N ≤ j → x.2.val h j = 0 := by
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨(pow_center x n).symm.trans (congrArg Prod.fst hn), n, ?_⟩
    intro h j hj
    rw [← Nat.sub_add_cancel hj, ← pow_row, hn]
    rfl
  · rintro ⟨ha, n, hn⟩
    refine ⟨n, Prod.ext ((pow_center x n).trans ha) ?_⟩
    apply Subtype.ext
    funext h j
    exact (pow_row x n h j).trans (hn h _ (by omega))

/-- On finitely many labels every row cutoff can be made uniform. -/
theorem finite_transient_iff [Fintype I] (x : Sections I) :
    x ∈ transient (forward I) ↔ x.1 = 0 := by
  rw [transient_iff]
  refine ⟨And.left, fun hx => ⟨hx, ?_⟩⟩
  choose n hn using x.2.property
  refine ⟨Finset.univ.sup n, fun h j hj => hn h j ?_⟩
  exact (Finset.le_sup (f := n) (Finset.mem_univ h)).trans hj

/-- Restriction to the central values is defined on the reversible quotient. -/
def restriction (I : Type*) : (Sections I ⧸ transient (forward I)) →ₗ[ℚ] (I → ℚ) :=
  (transient (forward I)).liftQ (LinearMap.fst ℚ _ _)
    (fun x hx => ((transient_iff x).mp hx).1)

theorem restriction_apply (x : Sections I) :
    restriction I ((transient (forward I)).mkQ x) = x.1 := rfl

theorem restriction_onto (I : Type*) : Function.Surjective (restriction I) :=
  fun a => ⟨(transient (forward I)).mkQ (a, 0), rfl⟩

/-- With finitely many labels the reversible quotient consists of one line per label. -/
noncomputable def finiteEquiv (I : Type*) [Fintype I] :
    (Sections I ⧸ transient (forward I)) ≃ₗ[ℚ] (I → ℚ) :=
  LinearEquiv.ofBijective (restriction I) ⟨by
    intro x y h
    obtain ⟨a, rfl⟩ := (transient (forward I)).mkQ_surjective x
    obtain ⟨b, rfl⟩ := (transient (forward I)).mkQ_surjective y
    apply (Submodule.Quotient.eq (transient (forward I)) (x := a) (y := b)).2
    exact (finite_transient_iff _).2 (sub_eq_zero.mpr (show a.1 = b.1 from h)),
    restriction_onto I⟩

/-- The actual automorphism induced by exact returns on this quotient. -/
def action (I : Type*) := reversible (forward I) (reverse I) forward_reverse

theorem finite_action [Fintype I] (x : Sections I ⧸ transient (forward I)) :
    action I x = x := by
  obtain ⟨a, rfl⟩ := (transient (forward I)).mkQ_surjective x
  apply (finiteEquiv I).injective
  rfl

/-- Both signs and every repetition have one unit of trace per retained label.
No identification or averaging of distinct labels is implicit. -/
theorem finite_signed_trace (I : Type*) [Fintype I] (m : ℤ) :
    LinearMap.trace ℚ _ ((action I ^ m).toLinearMap) = (Fintype.card I : ℚ) := by
  let V := Sections I ⧸ transient (forward I)
  have ha : action I = 1 := LinearEquiv.ext finite_action
  have he : (action I ^ m).toLinearMap = (LinearMap.id : V →ₗ[ℚ] V) := by
    rw [ha, one_zpow]
    rfl
  have : Module.Finite ℚ V := Module.Finite.equiv (finiteEquiv I).symm
  rw [he, LinearMap.trace_id, (finiteEquiv I).finrank_eq, Module.finrank_pi]

end Curvy.BranchSupport
