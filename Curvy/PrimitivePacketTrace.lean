module

public import Curvy.PrimitiveAverage
public import Curvy.TimeCircleTrace

/-! # The transverse mean of the trace on a primitive orbit

A locally constant rational observable on the orbit labels factors through
a finite quotient. The time test uses complex Schwartz functions.
-/

@[expose] public section

namespace Curvy.PrimitivePacketTrace

open scoped FourierTransform SchwartzMap

/-- Each label contributes the time-circle trace multiplied by its observed
value. Normalize the finite label sum before passing to refinements. -/
noncomputable def measured {G : Type*} [Group G] [Fintype G] (f : G → ℚ)
    (φ : 𝓢(ℝ, ℂ)) (L : ℝ) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * ∑ g : G, (f g : ℂ) * ∑' k : ℤ, 𝓕 φ (k / L)

theorem measured_formula {G : Type*} [Group G] [Fintype G] (f : G → ℚ)
    (φ : 𝓢(ℝ, ℂ)) {L : ℝ} (hL : 0 < L) :
    measured f φ L = (PrimitiveAverage.mean G f : ℂ) * ((L : ℂ) * ∑' m : ℤ, φ (m*L)) := by
  unfold measured
  rw [TimeCircleTrace.poisson_period φ hL, ← Finset.sum_mul, ← mul_assoc,
    PrimitiveAverage.mean_apply]
  push_cast
  rfl

/-- The value agrees at every pair of comparable finite resolutions. -/
theorem measured_refines {G H : Type*} [Group G] [Group H] [Fintype G] [Fintype H]
    (r : G →* H) (hr : Function.Surjective r) (f : H → ℚ)
    (φ : 𝓢(ℝ, ℂ)) {L : ℝ} (hL : 0 < L) : measured (f ∘ r) φ L = measured f φ L := by
  rw [measured_formula _ _ hL, measured_formula _ _ hL, PrimitiveAverage.mean_pullback r hr]

theorem mass_at_return {G : Type*} [Group G] [Fintype G] (φ : 𝓢(ℝ, ℂ))
    {L : ℝ} (hL : 0 < L) (j : ℤ) (only_at : ∀ m : ℤ, m ≠ j → φ (m * L) = 0) :
    measured (fun _ : G => 1) φ L = (L : ℂ) * φ (j*L) := by
  rw [measured_formula _ _ hL, PrimitiveAverage.mean_one, Rat.cast_one, one_mul,
    tsum_eq_single j only_at]

/-- Modulo seven the primitive labels split into two Frobenius orbits.
A scalar time observable takes the same value on both, while the
orbit indicator distinguishes normalized Haar measure from evaluation. -/
theorem level_seven_label_test :
    let f : (ZMod 7)ˣ → ℚ := fun u =>
      if u.val = 1 ∨ u.val = 2 ∨ u.val = 4 then 1 else 0
    let frob := ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 7)
    (∀ u, f (frob*u) = f u) ∧ f 1 = 1 ∧ PrimitiveAverage.mean (ZMod 7)ˣ f = 1/2 := by
  have : Fact (1 < 7) := ⟨by decide⟩
  intro f frob
  refine ⟨by decide, by decide, ?_⟩
  let v := ZMod.unitOfCoprime 3 (by decide : Nat.Coprime 3 7)
  have split : f + PrimitiveAverage.translate v f = fun _ => (1 : ℚ) := by
    funext x
    simp only [Pi.add_apply, PrimitiveAverage.translate, f, v, Units.val_mul,
      ZMod.coe_unitOfCoprime]
    have htest : ∀ z : ZMod 7, z ≠ 0 →
        ((3*z = 1 ∨ 3*z = 2 ∨ 3*z = 4) ↔ ¬(z = 1 ∨ z = 2 ∨ z = 4)) := by decide
    by_cases hx : x.val = 1 ∨ x.val = 2 ∨ x.val = 4
    · have hn := mt (htest _ x.ne_zero).mp (not_not.mpr hx)
      simp only [Nat.cast_ofNat, hx, hn, ite_true, ite_false, add_zero]
    · have hy := (htest _ x.ne_zero).mpr hx
      simp only [Nat.cast_ofNat, hx, hy, ite_true, ite_false, zero_add]
  have h := congrArg (PrimitiveAverage.mean (ZMod 7)ˣ) split
  rw [map_add, PrimitiveAverage.mean_translate, PrimitiveAverage.mean_one] at h
  linarith

end Curvy.PrimitivePacketTrace
