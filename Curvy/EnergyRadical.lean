module

public import Curvy.SpectralEnergy

/-! # Exactly when do the spectral energies separate cohomology classes? -/

@[expose] public section
namespace Curvy.Descent
open Geometry Complex Filter Topology
noncomputable section

variable (D : Levels)

def separates : Prop :=
  ∀ x : H₁ D, (∀ F : Finset (Spec D), energy F x = 0) → x = 0

def simple : Prop := ∀ z : Spec D, lengthAt D z.val = 1

/-- A repeated zero produces a nonzero square-zero class in the common radical. -/
theorem repeated_witness (z : Spec D) (hz : 2 ≤ lengthAt D z.val) :
    ∃ x : H₁ D, x ≠ 0 ∧ x^2 = 0 ∧ ∀ F : Finset (Spec D), energy F x = 0 := by
  rw [length_eq] at hz
  obtain ⟨G,_,he⟩ := split_symbol z.val
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hz
  let a := shift z.val
  let b := a^m * G
  let f := a*b
  have h : relation = a * f := by
    rw [he, hm, pow_add]
    unfold f b a
    ring
  have hn : descend D f ≠ 0 := by
    intro hf
    have hd : relation ∣ f := (killed f).mp (by
      rw [← degree_one_apply D, hf, map_zero])
    obtain ⟨q,hq⟩ := hd
    have heq : relation * 1 = relation * (a * q) := by
      calc
        relation * 1 = a * f := by rw [mul_one, ← h]
        _ = a * (relation * q) := congrArg (a * ·) hq
        _ = _ := by ring
    have hv := congrArg (fun u : E => u.val z.val) (theta_cancel heq)
    change (1 : ℂ) = (z.val-z.val)*q.val z.val at hv
    simp at hv
  have hs : (descend D f)^2 = 0 := by
    rw [← map_pow, exact_at_one]
    refine ⟨coordinates D b, ?_⟩
    rw [differential_eq, h]
    unfold f
    ring
  refine ⟨_,hn,hs,fun F => (energy_zero F _).mpr ?_⟩
  intro w _
  have hv := congrArg (character w) hs
  rw [map_pow, map_zero] at hv
  exact sq_eq_zero_iff.mp hv

private theorem slope_value {f a : E} {p : ℂ} (hf : f = shift p * a) :
    deriv f.val p = a.val p := by
  have hh : f.val = (fun s : ℂ => s-p) * a.val := by rw [hf]; rfl
  rw [hh, (((hasDerivAt_id' p).sub_const p).mul ((diff a p).hasDerivAt)).deriv]
  simp

/-- Divide two entire functions, removing each simple zero locally. -/
theorem divide_simple (hs : simple D) (f : E)
    (hf : ∀ z : Spec D, f.val z.val = 0) : relation ∣ f := by
  classical
  let Q (s : ℂ) := if symbol s = 0 then deriv f.val s / deriv symbol s
    else f.val s / symbol s
  have hz (s : ℂ) (h : symbol s = 0) : f.val s = 0 ∧ depth s = 1 := by
    let z := (spectrumEquiv D).symm ⟨s, (spectrum s).mpr h⟩
    have he := hs z
    rw [length_eq] at he
    exact ⟨hf z,he⟩
  have hq : Differentiable ℂ Q := by
    intro p
    by_cases hp : symbol p = 0
    · obtain ⟨h0,hm⟩ := hz p hp
      obtain ⟨b,hb,he⟩ := split_symbol p
      rw [hm,pow_one] at he
      obtain ⟨a,ha⟩ := factor_at f p
      rw [h0,map_zero,sub_zero] at ha
      have hd : deriv symbol p = b.val p := slope_value he
      apply ((diff a p).div (diff b p) hb).congr_of_eventuallyEq
      filter_upwards [(diff b).continuous.continuousAt.eventually_ne hb] with s hn
      by_cases hsp : s = p
      · subst s
        simp [Q,hp,hd,slope_value ha]
      have hb' : symbol s = (s-p)*b.val s := congrArg (fun u : E => u.val s) he
      have ha' : f.val s = (s-p)*a.val s := congrArg (fun u : E => u.val s) ha
      have hne := sub_ne_zero.mpr hsp
      simp only [Q, hb', ha', ite_eq_right (mul_ne_zero hne hn), Pi.div_apply,
        mul_div_mul_left _ _ hne]
    · apply ((diff f p).div (symbol_entire p) hp).congr_of_eventuallyEq
      filter_upwards [symbol_entire.continuous.continuousAt.eventually_ne hp] with s hn
      simp [Q,hn]
  refine ⟨⟨Q,hq⟩,?_⟩
  apply Subtype.ext
  funext s
  change f.val s = symbol s * Q s
  by_cases h : symbol s = 0
  · rw [(hz s h).1,h,zero_mul]
  · simp [Q,h,mul_div_cancel₀ _ h]

theorem separates_iff : separates D ↔ simple D := by
  constructor
  · intro h z
    have hp : 0 < lengthAt D z.val := by exact_mod_cast length_pos z
    by_contra hn
    obtain ⟨x,hx,_,he⟩ := repeated_witness D z (by omega)
    exact hx (h x he)
  · intro h x he
    obtain ⟨f,rfl⟩ := (show Function.Surjective (descend D) from Ideal.Quotient.mk_surjective) x
    have hd := divide_simple D h f (fun z =>
      (energy_zero {z} _).mp (he {z}) z (Finset.mem_singleton_self _))
    apply (degree_one D).injective
    rw [map_zero, degree_one_apply, killed]
    exact hd

end
end Curvy.Descent
