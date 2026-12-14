module

public import Curvy.ReturnClasses.Pairing

/-! # Finite families of marked returns

Product of the integral complexes and tensor product of the operators on
functions. Markings may differ by position, even at one and the same prime.
-/

@[expose] public section
namespace Curvy.ReturnClasses
noncomputable section

structure Family (I : Type) where
  p : I → ℕ
  depth : I → ℕ
  pos : ∀ i, 0 < p i

namespace Family
variable {I : Type} (F : Family I)

instance (i : I) : NeZero (F.p i) := ⟨(F.pos i).ne'⟩

abbrev A (i : I) := Raw (F.p i) (F.depth i)
abbrev Labels := ∀ i, F.A i
abbrev C₀ := ∀ i, F.A i × Invisible (F.p i) (F.depth i)
abbrev C₁ := ∀ i, F.A i × F.A i

def differential : F.C₀ →+ F.C₁ where
  toFun x i := boundary (F.p i) (F.depth i) (x i)
  map_zero' := by ext1 i; exact map_zero _
  map_add' := by intro x y; ext1 i; exact map_add _ _ _

theorem exact_left : Function.Injective F.differential := by
  intro x y h
  exact funext fun i => degree_zero _ _ (congrFun h i)

theorem returns (x : F.C₀) :
    F.differential (fun i => F.p i • x i) = fun i => F.p i • F.differential x i :=
  funext fun i => chain_map (F.p i) (F.depth i) (x i)

abbrev Cohomology := F.C₁ ⧸ F.differential.range

def components : F.C₁ →+ (∀ i, H (F.p i) (F.depth i)) where
  toFun x i := QuotientAddGroup.mk' (boundary (F.p i) (F.depth i)).range (x i)
  map_zero' := by ext1 i; exact map_zero _
  map_add' := by intro x y; ext1 i; exact map_add _ _ _

theorem exact_right : F.differential.range = F.components.ker := by
  ext x
  change (∃ y, F.differential y = x) ↔ F.components x = 0
  constructor
  · rintro ⟨y,rfl⟩
    funext i
    exact (QuotientAddGroup.eq_zero_iff (N := (boundary (F.p i) (F.depth i)).range) _).mpr
      ⟨y i,rfl⟩
  · intro h
    have lifts (i : I) : ∃ y, boundary (F.p i) (F.depth i) y = x i :=
      (QuotientAddGroup.eq_zero_iff (N := (boundary (F.p i) (F.depth i)).range) _).mp
        (congrFun h i)
    choose y hy using lifts
    exact ⟨y,funext hy⟩

theorem onto_components : Function.Surjective F.components := by
  intro x
  choose y hy using fun i => QuotientAddGroup.mk'_surjective
    (boundary (F.p i) (F.depth i)).range (x i)
  exact ⟨y,funext hy⟩

def splitClasses : F.Cohomology ≃+ (∀ i, H (F.p i) (F.depth i)) :=
  (QuotientAddGroup.quotientAddEquivOfEq F.exact_right).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective F.components F.onto_components)

def obstruction (u v : I → ℕ) : F.Cohomology :=
  QuotientAddGroup.mk' F.differential.range (fun i => (↑(u i),↑(v i)))

theorem vanish (u v : I → ℕ) :
    F.obstruction u v = 0 ↔ ∀ i, u i ≡ v i [MOD (F.p i)^(F.depth i)] := by
  rw [← F.splitClasses.injective.eq_iff,map_zero,funext_iff]
  exact forall_congr' fun i => slot_zero _ _ _ _

variable [Fintype I]

theorem size : Nat.card F.Cohomology = ∏ i, F.p i ^ F.depth i := by
  rw [Nat.card_congr F.splitClasses.toEquiv,Nat.card_pi]
  simp only [order]

variable [DecidableEq I]

/-- The matrix on functions of all residue coordinates. -/
def tensor (u : I → ℕ) : Matrix F.Labels F.Labels ℝ :=
  Matrix.of fun x y => ∏ i, marked (F.p i) (F.depth i) (u i) (x i) (y i)

theorem tensor_power (u : I → ℕ) (m : ℕ) (x y : F.Labels) :
    (F.tensor u ^ (m+1)) x y =
      ∏ i, (marked (F.p i) (F.depth i) (u i) ^ (m+1)) (x i) (y i) := by
  classical
  induction m generalizing x y with
  | zero => simp [tensor]
  | succ m ih =>
    rw [pow_succ,Matrix.mul_apply]
    simp only [ih]
    simp only [pow_succ _ (m+1),Matrix.mul_apply,Fintype.prod_sum,
      tensor,Matrix.of_apply,Finset.prod_mul_distrib]

theorem tensor_trace (u : I → ℕ) (m : ℕ) :
    (F.tensor u ^ (m+1)).trace = ∏ i, 1 / Real.sqrt ((F.p i : ℝ)^(m+1)) := by
  classical
  calc
    _ = ∏ i, (marked (F.p i) (F.depth i) (u i) ^ (m+1)).trace := by
      simp only [Matrix.trace,Matrix.diag_apply,F.tensor_power,Fintype.prod_sum]
    _ = _ := by simp only [marked_trace]

def readout (u v : I → ℕ) := (F.tensor u * (F.tensor v).transpose).trace

theorem factor (u v : I → ℕ) :
    F.readout u v = ∏ i, pairing (F.p i) (F.depth i) (u i) (v i) := by
  classical
  unfold readout pairing
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.transpose_apply,
    Fintype.prod_sum,tensor,Matrix.of_apply,Finset.prod_mul_distrib]

/-- Both cases use exactly the same tensor product and half-density weights. -/
theorem detect (u v : I → ℕ) [Decidable (F.obstruction u v = 0)] :
    F.readout u v = if F.obstruction u v = 0 then (Nat.card F.Cohomology : ℝ) else 0 := by
  rw [factor,size,Nat.cast_prod]
  split
  · rename_i h
    apply Finset.prod_congr rfl
    intro i _
    rw [pairing_eq,ite_eq_left ((F.vanish u v).mp h i),Nat.cast_pow]
  · rename_i h
    obtain ⟨i,hi⟩ := not_forall.mp (mt (F.vanish u v).mpr h)
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [pairing_eq,ite_eq_right hi]

end Family
end
end Curvy.ReturnClasses
