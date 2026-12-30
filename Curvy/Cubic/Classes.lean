module

public import Curvy.Cubic.Places

/-! # Cycle types from the Frobenius congruence, without a splitting table -/

@[expose] public section
namespace Curvy.CubicField
open NumberField Polynomial Ideal
noncomputable section

abbrev S₃ := Equiv.Perm (Fin 3)
def swap : S₃ := Equiv.swap 0 1
def cycle : S₃ := swap * Equiv.swap 1 2

theorem fixing_last (τ : S₃) (h : τ 2 = 2) : τ = 1 ∨ τ = swap := by
  have h₀ : τ 0 ≠ τ 2 := τ.injective.ne (by decide)
  have h₁ : τ 1 ≠ τ 2 := τ.injective.ne (by decide)
  have h₂ : τ 0 ≠ τ 1 := τ.injective.ne (by decide)
  by_cases e : τ 0 = 0
  · left
    apply Equiv.ext
    intro i
    fin_cases i <;> simp only [Equiv.Perm.one_apply, Fin.zero_eta,
      Fin.reduceFinMk] <;> omega
  · right
    apply Equiv.ext
    intro i
    fin_cases i <;> simp [swap, Equiv.swap_apply_def] <;> omega

/-- With a unique fixed point, put it last in the numbering. -/
theorem one_fixed (σ : S₃) (h : ∃! i, σ i = i) : ∃ b : S₃, b⁻¹ * σ * b = swap := by
  obtain ⟨i,hi,hu⟩ := h
  let b := Equiv.swap 2 i
  have hb : b 2 = i := Equiv.swap_apply_left _ _
  have hl : (b⁻¹ * σ * b : S₃) 2 = 2 := by
    simp only [Equiv.Perm.mul_apply, hb, hi]
    exact b.symm_apply_eq.mpr hb.symm
  refine ⟨b,(fixing_last _ hl).resolve_left ?_⟩
  intro he
  have hσ : σ = 1 := by
    have hh := congrArg (fun g : S₃ => b*g*b⁻¹) he
    simpa [mul_assoc] using hh
  have heq : (0 : Fin 3) = 1 :=
    (hu 0 (by rw [hσ]; rfl)).trans (hu 1 (by rw [hσ]; rfl)).symm
  exact (by decide : (0 : Fin 3) ≠ 1) heq

theorem no_fixed (σ : S₃) (h : ∀ i, σ i ≠ i) : ∃ b : S₃, b⁻¹ * σ * b = cycle := by
  have hi := h 0
  have hj := h 1
  have hk := h 2
  have h₀ : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
  have h₁ : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  have h₂ : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  by_cases e : σ 0 = 1
  · refine ⟨1, ?_⟩
    rw [inv_one, one_mul, mul_one]
    apply Equiv.ext
    intro i
    fin_cases i <;> simp [cycle, swap, Equiv.swap_apply_def] <;> omega
  · have hσ : σ = swap * cycle * swap⁻¹ := by
      apply Equiv.ext
      intro i
      fin_cases i <;> simp [cycle, swap, Equiv.swap_apply_def] <;> omega
    exact ⟨swap, by rw [hσ]; simp [mul_assoc]⟩

namespace Place
variable {K : Type*} [Field K] [NumberField K]
variable {p : ℕ} (P : Place K p) (F : Frame K)

theorem fixed_iff [Fact p.Prime] (hp : p ≠ 229) {σ : Gal(K/ℚ)}
    (h : IsArithFrobAt ℤ σ P.Q) (i : Fin 3) :
    F.action σ i = i ↔ P.values F i ^ p = P.values F i := by
  rw [← P.frob_action F h, (P.injective F hp).eq_iff]

theorem at_two (P : Place K 2) {σ : Gal(K/ℚ)} (h : IsArithFrobAt ℤ σ P.Q) :
    ∃ b : S₃, b⁻¹ * F.action σ * b = swap := by
  let := P.char
  have h2 : (2 : P.Res) = 0 := by exact_mod_cast CharP.cast_eq_zero P.Res 2
  have fixed (i : Fin 3) : F.action σ i = i ↔ P.values F i = 1 := by
    rw [P.fixed_iff F (by decide) h]
    constructor
    · intro he
      have hz : P.values F i * (P.values F i - 1) = 0 := by linear_combination he
      rcases mul_eq_zero.mp hz with hz | hz
      · have hw := P.values_root F i
        simp [hz,f] at hw
      · exact sub_eq_zero.mp hz
    · intro he; rw [he, one_pow]
  apply one_fixed
  simp_rw [fixed]
  have hv := P.values_factor F 1
  have hw : f (1 : P.Res) = 0 := by unfold f; linear_combination -h2
  rw [map_one, hw, eq_comm] at hv
  simp only [mul_eq_zero, sub_eq_zero] at hv
  obtain ⟨i,hi⟩ : ∃ i, P.values F i = 1 := by
    rcases hv with (h0|h1)|h2'
    · exact ⟨0,h0.symm⟩
    · exact ⟨1,h1.symm⟩
    · exact ⟨2,h2'.symm⟩
  exact ⟨i,hi,fun j hj => P.injective F (by decide) (hj.trans hi.symm)⟩

theorem at_three (P : Place K 3) {σ : Gal(K/ℚ)} (h : IsArithFrobAt ℤ σ P.Q) :
    ∃ b : S₃, b⁻¹ * F.action σ * b = cycle := by
  let := P.char
  have h3 : (3 : P.Res) = 0 := by exact_mod_cast CharP.cast_eq_zero P.Res 3
  apply no_fixed
  intro i hi
  have hfix := (P.fixed_iff F (by decide) h i).mp hi
  have hr := P.values_root F i
  unfold f at hr
  apply one_ne_zero (α := P.Res)
  linear_combination hr - hfix + P.values F i * h3

end Place
end
end Curvy.CubicField
