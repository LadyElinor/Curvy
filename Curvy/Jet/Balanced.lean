module

public import Curvy.Jet.Integer

/-! # A common integer on balanced Witt columns

The same unscaled integer h is required at every prime. The Witt inputs
are local, as are the square roots and the auxiliary first-order lifts.
The second coordinate is normalized by fixing the lower right entry to 1/t.
-/

@[expose] public section
noncomputable section
namespace Curvy.JetContent

open PrimeOrders.LocalX Periods TrivSqZeroExt
variable {p n h : ℕ} [Fact p.Prime] {s t : ℂ_[p]}

private theorem balance_radius (ht : t ≠ 0) (hs : t^2 = s) : radius s ‖t‖ = ‖t‖ := by
  rw [radius, ← hs, norm_pow, pow_two, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr ht),
    max_self]

/-- Fixing the lower right entry cuts out an exact ball for the second reading. -/
theorem column_ball (ht : t ≠ 0) (hs : t^2 = s) (z : ℂ_[p]) :
    (∃ b : Column p, Allowed ‖t‖ b ∧ b.2.fst = t⁻¹ ∧ (output s b).fst = 0 ∧
      (output s b).snd = t⁻¹*z) ↔ ‖z - D s‖ ≤ ‖s‖ := by
  have hr := balance_radius ht hs
  have hpos := norm_pos_iff.mpr ht
  have e : ‖t⁻¹*z - t⁻¹*D s‖ ≤ ‖t‖ ↔ ‖z - D s‖ ≤ ‖s‖ := by
    rw [← mul_sub, norm_mul, norm_inv, inv_mul_le_iff₀ hpos, ← hs, norm_pow, pow_two ‖t‖]
  rw [← e]
  constructor
  · rintro ⟨b, hb, hy, hk, he⟩
    have a := kernel_residual hb hk
    rwa [hy, he, hr] at a
  intro he
  obtain ⟨b,hb,hk,hy⟩ := free_kernel (y := t⁻¹) s hpos
    (by rw [hr, norm_inv, mul_inv_cancel₀ hpos.ne'])
  have a := kernel_residual hb hk
  rw [hy, hr] at a
  let u := t⁻¹*z - (output s b).snd
  have hu : ‖u‖ ≤ ‖t‖ := by
    unfold u
    rw [norm_sub_rev] at a
    simpa using plus he a
  refine ⟨(coord b.1.fst (b.1.snd + u), b.2), ⟨⟨hb.1.1, ?_⟩, hb.2⟩, hy, hk, ?_⟩
  · rw [coord_snd, coord_fst, add_right_comm]
    exact plus hb.1.2 hu
  · simp only [second_eq, coord_snd, u]
    ring

def realizes (s z : ℂ_[p]) (T : Layer p) : Prop :=
  ∃ w : Input p, (column T w).2.fst = T.fst⁻¹ ∧ (output s (column T w)).fst = 0 ∧
    (output s (column T w)).snd = T.fst⁻¹*z

theorem witt_ball {T : Layer p} (hf : Fits ‖T.fst‖ T) (ht : T.fst ≠ 0)
    (hs : T.fst^2 = s) (z : ℂ_[p]) : realizes s z T ↔ ‖z - D s‖ ≤ ‖s‖ := by
  rw [← column_ball ht hs]
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨_, (column_image hf ht _).mp ⟨w,rfl⟩, hw⟩
  · rintro ⟨b, hb, hw⟩
    obtain ⟨w,rfl⟩ := (column_image hf ht b).mpr hb
    exact ⟨w,hw⟩

/-- One integer in all completions, with local integral Witt witnesses. -/
def shared (n h : ℕ) : Prop :=
  ∀ (q : ℕ) [Fact q.Prime], ∃ t : O q, inc q t ^ 2 = (n : ℂ_[q]) ∧
    realizes (n : ℂ_[q]) h (read q (bracket t))

theorem local_witness (p : ℕ) [Fact p.Prime] (hn : n ≠ 0) :
    (∃ t : O p, inc p t ^ 2 = (n : ℂ_[p]) ∧
      realizes (n : ℂ_[p]) h (read p (bracket t))) ↔ matchesAt p n h := by
  have e (t : O p) (ht : inc p t ^ 2 = (n : ℂ_[p])) :
      realizes (n : ℂ_[p]) h (read p (bracket t)) ↔ matchesAt p n h := by
    have a : (read p (bracket t)).fst^2 = (n : ℂ_[p]) := by
      rw [read_bracket, coord_fst, ht]
    have b : (read p (bracket t)).fst ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by decide : 2 ≠ 0)] at a
      exact (Nat.cast_ne_zero.mpr hn) a.symm
    exact witt_ball (bracket_fit t) b a _
  constructor
  · rintro ⟨t, ht, h⟩
    exact (e t ht).mp h
  · intro hm
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (n : ℂ_[p]) (by decide : 0 < 2)
    have hu : ‖y‖ ≤ 1 := le_of_pow_le_pow_left₀ (n := 2) (by decide) zero_le_one
      (by rw [← norm_pow, hy, one_pow]; exact nat_bound _)
    let t : O p := ⟨y, (mem_iff _).mpr hu⟩
    exact ⟨t, hy, (e t hy).mpr hm⟩

theorem shared_iff (hn : n ≠ 0) : shared n h ↔ h ≡ slope n [MOD n] := by
  rw [← matches_iff hn]
  exact forall_congr' fun q => forall_congr' fun _ => local_witness q hn

end Curvy.JetContent
end
