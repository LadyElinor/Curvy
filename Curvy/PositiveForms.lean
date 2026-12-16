module

public import Curvy.EnergyRadical

/-! # The obstruction to positive forms for the centered generator

The algebraic adjoint identity is X* = 1 - X. In shifted coordinates
this exchanges s with 1 - conj s and introduces a minus sign.
-/

@[expose] public section
namespace Curvy.Descent
open Geometry Complex
open scoped ComplexConjugate
noncomputable section

variable (D : Levels)

def translate (s : ℂ) := descend D (shift s)
def scalar (c : ℂ) := descend D (algebraMap ℂ E c)

/-- Linear in the first variable. No continuity or completion is required. -/
structure PositiveForm where
  B : H₁ D → H₁ D → ℂ
  add : ∀ x y z, B (x+y) z = B x z + B y z
  scale : ∀ c x y, B (scalar D c * x) y = c * B x y
  symmetry : ∀ x y, B y x = conj (B x y)
  nonneg : ∀ x, 0 ≤ (B x x).re
  adjoint : ∀ s x y, B (translate D s * x) y = - B x (translate D (1 - conj s) * y)

def enoughForms : Prop :=
  ∀ x : H₁ D, x ≠ 0 → ∃ P : PositiveForm D, P.B x x ≠ 0

theorem form_zero (P : PositiveForm D) (x : H₁ D) : P.B 0 x = 0 := by
  have h := P.add 0 0 x
  rw [zero_add] at h
  exact add_left_cancel (show P.B 0 x + P.B 0 x = P.B 0 x + 0 by rw [add_zero]; exact h.symm)

theorem eigenvector (z : Spec D) {f : E} (hf : relation = shift z.val * f) :
    descend D f ≠ 0 ∧ translate D z.val * descend D f = 0 := by
  constructor
  · intro h
    have hd : relation ∣ f := (killed f).mp (by rw [← degree_one_apply D, h, map_zero])
    obtain ⟨q,hq⟩ := hd
    have he : relation * 1 = relation * (shift z.val * q) := by
      calc
        relation * 1 = shift z.val * f := by rw [mul_one, ← hf]
        _ = shift z.val * (relation * q) := congrArg (shift z.val * ·) hq
        _ = _ := by ring
    have hv := congrArg (fun u : E => u.val z.val) (theta_cancel he)
    change (1 : ℂ) = (z.val-z.val)*q.val z.val at hv
    simp at hv
  · rw [translate, ← map_mul, ← hf, exact_at_one]
    exact ⟨coordinates D 1, (differential_eq D 1).trans (mul_one _)⟩

theorem forms_force_rh (h : enoughForms D) : RiemannHypothesis := by
  apply (rh_iff_spectrum D).mpr
  intro z
  have hz : relation.val z.val = 0 := (spectrum _).mp (spectrumEquiv D z).property
  obtain ⟨f,hf⟩ := factor_at relation z.val
  rw [hz, map_zero, sub_zero] at hf
  obtain ⟨hn,hx⟩ := eigenvector D z hf
  obtain ⟨P,hP⟩ := h _ hn
  let c := z.val - (1 - conj z.val)
  have he : translate D (1-conj z.val) = translate D z.val + scalar D c := by
    have e : shift (1-conj z.val) = shift z.val + algebraMap ℂ E c := by
      apply Subtype.ext
      funext w
      change w - (1 - conj z.val) = w - z.val + c
      unfold c
      ring
    exact congrArg (descend D) e
  have hB := P.adjoint (1-conj z.val) (descend D f) (descend D f)
  rw [map_sub, map_one, starRingEnd_self_apply, sub_sub_cancel, hx, P.symmetry 0 (descend D f),
    form_zero, map_zero, neg_zero, he, add_mul, hx, zero_add, P.scale] at hB
  have hc := (mul_eq_zero.mp hB).resolve_right hP
  have hr := congrArg Complex.re hc
  simp [c] at hr
  linarith

theorem forms_force_simple (h : enoughForms D) : simple D := by
  intro z
  have hline := (rh_iff_spectrum D).mp (forms_force_rh D h) z
  have he : 1-conj z.val = z.val := by
    apply Complex.ext <;> simp [hline]; norm_num
  have hp : 0 < lengthAt D z.val := by exact_mod_cast length_pos z
  by_contra hn
  have hm : 2 ≤ depth z.val := by rw [← length_eq D]; omega
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨G,_,hg⟩ := split_symbol z.val
  let b := shift z.val ^ m * G
  have hf : relation = shift z.val * (shift z.val * b) := by
    rw [hg,hm,pow_add]
    unfold b
    ring
  obtain ⟨h0,hx⟩ := eigenvector D z hf
  obtain ⟨P,hP⟩ := h _ h0
  have hB := P.adjoint z.val (descend D b) (descend D (shift z.val * b))
  rw [he, hx, P.symmetry 0 (descend D b)] at hB
  rw [form_zero, map_zero, neg_zero, translate, ← map_mul] at hB
  exact hP hB

def pointForm (h : RiemannHypothesis) (z : Spec D) : PositiveForm D where
  B x y := character z x * conj (character z y)
  add x y w := by
    have surj : Function.Surjective (descend D) := Ideal.Quotient.mk_surjective
    obtain ⟨f,rfl⟩ := surj x
    obtain ⟨g,rfl⟩ := surj y
    exact add_mul (f.val z.val) (g.val z.val) _
  scale c x y := by
    have hc : character z (scalar D c) = c := rfl
    rw [map_mul, hc, mul_assoc]
  symmetry x y := by rw [map_mul, starRingEnd_self_apply, mul_comm]
  nonneg x := by
    rw [mul_conj, ofReal_re]
    exact normSq_nonneg _
  adjoint s x y := by
    have hd (w : ℂ) : character z (translate D w) = z.val - w := rfl
    have hc : conj z.val = 1-z.val := by
      apply Complex.ext <;> simp [(rh_iff_spectrum D).mp h z]; norm_num
    rw [map_mul, hd, map_mul (character z) (translate D (1 - conj s)), hd,
      map_mul, map_sub, map_sub, map_one, starRingEnd_self_apply, hc]
    ring

theorem forms_iff : enoughForms D ↔ RiemannHypothesis ∧ simple D := by
  refine ⟨fun h => ⟨forms_force_rh D h, forms_force_simple D h⟩, ?_⟩
  rintro ⟨h,hs⟩ x hn
  by_contra! hb
  apply hn
  apply (separates_iff D).mpr hs
  intro F
  apply (energy_zero F x).mpr
  intro z _
  have he : character z x * conj (character z x) = 0 := hb (pointForm D h z)
  simpa [mul_eq_zero] using he

end
end Curvy.Descent
