module

public import Curvy.RectangleKernel

/-! # Residues on the strip rectangle by subtraction of simple principal parts -/

@[expose] public section
namespace Curvy.Contour

open Complex Filter Topology MeasureTheory Set
open scoped Real
noncomputable section

def box (R : ℝ) (z : ℂ) := -1/2 ≤ z.re ∧ z.re ≤ 3/2 ∧ |z.im| ≤ R
def inside (R : ℝ) (z : ℂ) := -1/2 < z.re ∧ z.re < 3/2 ∧ |z.im| < R
def edge (R : ℝ) (z : ℂ) := box R z ∧ ¬inside R z

def principal (F : ℂ → ℂ) (p c : ℂ) : Prop :=
  ∃ H : ℂ → ℂ, DifferentiableAt ℂ H p ∧
    ∀ᶠ z in 𝓝[≠] p, F z = H z + c * kernel p z

theorem kernel_diff {p z : ℂ} (hz : z ≠ p) : DifferentiableAt ℂ (kernel p) z :=
  (differentiableAt_id.sub_const p).inv (sub_ne_zero.mpr hz)

variable {R : ℝ} {F G : ℂ → ℂ} {p c : ℂ}

theorem boundary_step (hr : 0 < R) (hp : inside R p)
    (hd : ∀ z, edge R z → DifferentiableAt ℂ G z)
    (he : ∀ z, edge R z → F z = G z + c * kernel p z) :
    boundary F (-1/2) (3/2) R =
      boundary G (-1/2) (3/2) R + c * (2 * π * I) := by
  have aux (u : ℝ → ℂ) {a b : ℝ} (hu : Continuous u)
      (h : ∀ x ∈ uIcc a b, edge R (u x)) :
      (∫ x in a..b, F (u x)) = (∫ x in a..b, G (u x)) + c * ∫ x in a..b, kernel p (u x) := by
    have hk (x : ℝ) (hx : x ∈ uIcc a b) : u x ≠ p := fun e => (h x hx).2 (e.symm ▸ hp)
    rw [intervalIntegral.integral_congr (g := fun x => G (u x) + c * kernel p (u x))
      (fun x hx => he _ (h x hx)), ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_add
    · exact ContinuousOn.intervalIntegrable fun x hx =>
        ((hd _ (h x hx)).continuousAt.comp hu.continuousAt).continuousWithinAt
    · exact ContinuousOn.intervalIntegrable fun x hx =>
        (continuousAt_const.mul ((kernel_diff (hk x hx)).continuousAt.comp
          hu.continuousAt)).continuousWithinAt
  have hor (y : ℝ) (hy : |y| = R) :
      across F (-1/2) (3/2) y = across G (-1/2) (3/2) y + c * across (kernel p) (-1/2) (3/2) y := by
    apply aux (fun x => line x y) (by unfold line; fun_prop)
    rw [uIcc_of_le (by norm_num : (-1/2 : ℝ) ≤ 3/2)]
    intro x hx
    simp [edge, box, inside, hx.1, hx.2, hy]
  have ver (x : ℝ) (hx : x = -1/2 ∨ x = 3/2) :
      segment F x R = segment G x R + c * segment (kernel p) x R := by
    apply aux (line x) (by unfold line; fun_prop)
    rw [uIcc_of_le (by linarith : -R ≤ R)]
    intro y hy
    rcases hx with rfl | rfl <;> norm_num [edge, box, inside, abs_le.mpr hy]
  rw [← kernel_boundary hp.1 hp.2.1 hp.2.2, boundary, boundary, boundary,
    hor _ (by rw [abs_neg, abs_of_pos hr]), hor _ (abs_of_pos hr), ver _ (Or.inr rfl),
    ver _ (Or.inl rfl)]
  ring

theorem remove_principal (h : principal F p c) :
    ∃ H : ℂ → ℂ, DifferentiableAt ℂ H p ∧ ∀ z, z ≠ p → H z = F z - c * kernel p z := by
  obtain ⟨G, hg, he⟩ := h
  classical
  let H := fun z => if z = p then G z else F z - c * kernel p z
  refine ⟨H, hg.congr_of_eventuallyEq ?_, fun z hz => ite_eq_right hz⟩
  rw [eventually_nhdsWithin_iff] at he
  filter_upwards [he] with z hz
  by_cases h : z = p
  · exact ite_eq_left h
  · simp [H, h, hz h]

theorem residues {ι : Type*} (hr : 0 < R) (s : Finset ι) (point : ι → ℂ)
    (inj : Function.Injective point) (w : ι → ℂ)
    (hi : ∀ i ∈ s, inside R (point i))
    (hp : ∀ i ∈ s, principal F (point i) (w i))
    (hd : ∀ z, box R z → (∀ i ∈ s, z ≠ point i) → DifferentiableAt ℂ F z) :
    boundary F (-1/2) (3/2) R = 2 * π * I * ∑ i ∈ s, w i := by
  classical
  induction s using Finset.induction_on generalizing F with
  | empty =>
    rw [Finset.sum_empty, mul_zero]
    have h := integral_boundary_rect_eq_zero_of_differentiableOn F
      (line (-1/2) (-R)) (line (3/2) R) (by
        simp only [line_re, line_im, uIcc_of_le (by norm_num : (-1/2 : ℝ) ≤ 3/2),
          uIcc_of_le (by linarith : -R ≤ R)]
        intro z hz
        obtain ⟨ha,hb⟩ := mem_reProdIm.mp hz
        exact (hd z ⟨ha.1, ha.2, abs_le.mpr hb⟩ (by simp)).differentiableWithinAt)
    simp only [line_re, line_im, smul_eq_mul] at h
    exact h
  | @insert i s hni ih =>
    obtain ⟨H, hdH, he⟩ := remove_principal (hp i (by simp))
    have hd' : ∀ z, box R z → (∀ j ∈ s, z ≠ point j) → DifferentiableAt ℂ H z := by
      intro z hz h
      by_cases hzi : z = point i
      · exact hzi.symm ▸ hdH
      have hF := hd z hz (by simpa using And.intro hzi h)
      exact (hF.sub ((kernel_diff hzi).const_mul (w i))).congr_of_eventuallyEq
        ((eventually_ne_nhds hzi).mono fun t ht => he t ht)
    have hp' : ∀ j ∈ s, principal H (point j) (w j) := by
      intro j hj
      have hn : point j ≠ point i := fun e => hni (inj e ▸ hj)
      obtain ⟨B,hb,hf⟩ := hp j (by simp [hj])
      refine ⟨_, hb.sub ((kernel_diff hn).const_mul (w i)), ?_⟩
      filter_upwards [hf, eventually_nhdsWithin_of_eventually_nhds (eventually_ne_nhds hn)] with t ht ht'
      rw [he t ht', ht, Pi.sub_apply]
      ring
    have hi' := hi i (by simp)
    rw [boundary_step (G := H) (c := w i) hr hi'
      (fun z hz => hd' z hz.1 fun j hj e => hz.2 (e.symm ▸ hi j (by simp [hj])))
      (fun z hz => by rw [he z (fun e => hz.2 (e.symm ▸ hi')), sub_add_cancel]),
      ih (fun j hj => hi j (by simp [hj])) hp' hd', Finset.sum_insert hni]
    ring

end
end Curvy.Contour
