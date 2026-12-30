module

public import Curvy.Cubic.Classes

/-! # The decomposition and inertia groups at 229 -/

@[expose] public section
namespace Curvy.CubicField
open NumberField Polynomial Ideal
open scoped Pointwise
noncomputable section

instance fact229 : Fact (Nat.Prime 229) := ⟨prime229⟩

/-- The permutation on roots, with the numbering changed by b. -/
def Frame.inBasis {K : Type*} [Field K] [NumberField K] (F : Frame K) (b : S₃) :
    Gal(K/ℚ) →* S₃ where
  toFun σ := b⁻¹ * F.action σ * b
  map_one' := by simp
  map_mul' := by intros; simp [mul_assoc]

theorem Frame.inBasis_apply {K : Type*} [Field K] [NumberField K] (F : Frame K)
    (b : S₃) (σ : Gal(K/ℚ)) (i : Fin 3) :
    b (F.inBasis b σ i) = F.action σ (b i) := by
  simp [inBasis]

namespace Place
variable {K : Type*} [Field K] [NumberField K] (P : Place K 229) (F : Frame K)

/-- The first two labels collide and the third remains separate. -/
def Adapted (b : S₃) : Prop :=
  P.values F (b 0) = P.values F (b 1) ∧ P.values F (b 0) ≠ P.values F (b 2)

theorem adapted_exists : ∃ b, P.Adapted F b := by
  let := P.char
  have hz : (229 : P.Res) = 0 := by exact_mod_cast CharP.cast_eq_zero P.Res 229
  have hd := congrArg P.red F.discriminant
  simp only [map_pow, map_mul, map_sub, map_ofNat, hz, pow_eq_zero_iff (by decide : 2 ≠ 0),
    mul_eq_zero, sub_eq_zero] at hd
  have h : ¬(P.values F 0 = P.values F 1 ∧ P.values F 0 = P.values F 2) := by
    rintro ⟨h1,h2⟩
    have e0 := P.values_factor F 0
    have e1 := P.values_factor F 1
    have em := P.values_factor F (-1)
    simp only [map_zero, map_one, map_neg, ← h1, ← h2, f] at e0 e1 em
    have he : (6 : P.Res) * P.values F 0 = 0 := by linear_combination e1 + em - 2*e0
    have hn : (6 : P.Res) ≠ 0 := by
      change ((6 : ℕ) : P.Res) ≠ 0
      rw [Ne, CharP.cast_eq_zero_iff P.Res 229]
      decide
    have hx := (mul_eq_zero.mp he).resolve_left hn
    simp [hx] at e0
  change ((P.values F 0 = P.values F 1 ∨ P.values F 0 = P.values F 2) ∨
    P.values F 1 = P.values F 2) at hd
  rcases hd with (h0|h0)|h0
  · exact ⟨1,h0,fun e => h ⟨h0,e⟩⟩
  · refine ⟨Equiv.swap 1 2, ?_⟩
    simpa [Adapted, Equiv.swap_apply_def] using
      And.intro h0 (show P.values F 0 ≠ P.values F 1 from fun e => h ⟨e,h0⟩)
  · refine ⟨Equiv.swap 0 2, ?_⟩
    simpa [Adapted, Equiv.swap_apply_def] using
      And.intro h0.symm (show P.values F 2 ≠ P.values F 0 from
        fun e => h ⟨e.symm.trans h0.symm,e.symm⟩)

/-- A decomposition element preserves the unique two-element reduction class. -/
theorem stabilizer_class {b : S₃} (hb : P.Adapted F b) {σ : Gal(K/ℚ)}
    (hσ : σ ∈ MulAction.stabilizer Gal(K/ℚ) P.Q) :
    F.inBasis b σ = 1 ∨ F.inBasis b σ = swap := by
  have h := Ideal.Quotient.eq.mp hb.1
  have hs := Ideal.smul_mem_pointwise_smul σ _ _ h
  rw [MulAction.mem_stabilizer_iff] at hσ
  rw [hσ, smul_sub, ← F.acted, ← F.acted, ← F.inBasis_apply, ← F.inBasis_apply] at hs
  let τ := F.inBasis b σ
  have he : P.values F (b (τ 0)) = P.values F (b (τ 1)) := Ideal.Quotient.eq.mpr hs
  have hn : τ 0 ≠ τ 1 := τ.injective.ne (by decide)
  have h02 := hb.2
  have h12 : P.values F (b 1) ≠ P.values F (b 2) := hb.1 ▸ h02
  have both : τ 0 ≠ 2 ∧ τ 1 ≠ 2 := by
    generalize τ 0 = i, τ 1 = j at he hn ⊢
    fin_cases i <;> fin_cases j <;> simp_all
  have h0 : τ 0 ≠ τ 2 := τ.injective.ne (by decide)
  have h1 : τ 1 ≠ τ 2 := τ.injective.ne (by decide)
  exact fixing_last τ (by omega)

variable [IsGalois ℚ K]

include F in
/-- The square root of 229 lies in the prime, so 229 belongs to its square. -/
theorem ramified : Nat.card (P.Q.inertia Gal(K/ℚ)) ≠ 1 := by
  let d := (F.r 0 - F.r 1) * (F.r 0 - F.r 2) * (F.r 1 - F.r 2)
  have he : d^2 = 229 := F.discriminant
  have hm : d^2 ∈ P.Q := by rw [he]; exact_mod_cast P.contains
  have hq : P.Q.IsPrime := inferInstance
  have hd := hq.mem_of_pow_mem 2 hm
  have hp : rational 229 ≠ ⊥ := by norm_num [rational]
  rw [Ideal.card_inertia_eq_ramificationIdxIn (rational 229) P.Q,
    Ideal.ramificationIdxIn_eq_ramificationIdx (rational 229) P.Q Gal(K/ℚ),
    ← Ideal.ramificationIdx'_eq_ramificationIdx (rational 229) P.Q hp,
    Ideal.ramificationIdx'_ne_one_iff (Ideal.map_le_of_le_comap
      (P.Q.over_def (rational 229)).le)]
  rw [rational, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem]
  simp only [Nat.cast_ofNat, map_ofNat]
  rw [← he, pow_two, pow_two]
  exact Ideal.mul_mem_mul hd hd

variable [IsSplittingField ℚ K poly]

theorem inertia_swap {b : S₃} (hb : P.Adapted F b) :
    ∃ τ ∈ P.Q.inertia Gal(K/ℚ), F.inBasis b τ = swap := by
  have hn : P.Q.inertia Gal(K/ℚ) ≠ ⊥ := by
    intro h
    apply P.ramified F
    rw [h]
    simp
  obtain ⟨⟨τ,hτ⟩,hne⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hn
  refine ⟨τ,hτ,(P.stabilizer_class F hb (Ideal.inertia_le_stabilizer P.Q hτ)).resolve_left ?_⟩
  intro he
  apply hne
  apply Subtype.ext
  change τ = 1
  apply F.faithful
  have hx := congrArg (fun g : S₃ => b*g*b⁻¹) he
  simpa [Frame.inBasis, mul_assoc] using hx

include F in
/-- The decomposition group is exactly inertia. The residual Frobenius is trivial. -/
theorem decomposition_eq_inertia :
    MulAction.stabilizer Gal(K/ℚ) P.Q = P.Q.inertia Gal(K/ℚ) := by
  obtain ⟨b,hb⟩ := P.adapted_exists F
  obtain ⟨τ,hτ,ht⟩ := P.inertia_swap F hb
  have hi : Function.Injective (F.inBasis b) := by
    intro x y h
    exact F.faithful (mul_left_cancel (mul_right_cancel
      (show b⁻¹ * F.action x * b = b⁻¹ * F.action y * b from h)))
  refine le_antisymm ?_ (Ideal.inertia_le_stabilizer _)
  intro σ hσ
  rcases P.stabilizer_class F hb hσ with e|e
  · rw [hi (e.trans (map_one _).symm)]
    exact Subgroup.one_mem _
  · rw [hi (e.trans ht.symm)]
    exact hτ

end Place
end
end Curvy.CubicField
