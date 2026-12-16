module

public import Curvy.Companions.Local

/-! # A local-to-global criterion for four compatible companion pairs

The balance equations govern existence. Common parity is the only extra
condition imposed by simultaneous primitivity. Scaling the entire profile
by two repairs parity but cannot repair a failed balance equation.
-/

@[expose] public section
namespace Curvy.Companions
noncomputable section

def Profile.trials (m : Profile) : ℕ := 9^m.product.primeFactors.card

lemma Profile.scale_pos {m : Profile} {k : ℕ} (hm : m.positive) (hk : 0 < k) :
    (m.scale k).positive :=
  ⟨Nat.mul_pos hk hm.1, Nat.mul_pos hk hm.2.1,
    Nat.mul_pos hk hm.2.2.1, Nat.mul_pos hk hm.2.2.2⟩

lemma Profile.scale_parity (m : Profile) (k : ℕ) :
    (m.scale k).sameParity ↔ m.sameParity ∨ 2 ∣ k := by
  simp only [sameParity,scale]
  rw [Nat.mul_mod k m.u, Nat.mul_mod k m.v, Nat.mul_mod k m.w, Nat.mul_mod k m.t]
  rcases (show k%2 = 0 ∨ k%2 = 1 by omega) with h|h <;> rw [h] <;>
    simp [Nat.dvd_iff_mod_eq_zero,h]

theorem trials_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : Profile,
      (m.trials:ℝ) ≤ C * (ThreeSites.radical m.product:ℝ)^ε := by
  obtain ⟨C,hC,h⟩ := CompanionSieve.support_bound 9 (by norm_num) ε hε
  refine ⟨C,hC,fun m => ?_⟩
  unfold Profile.trials
  push_cast
  exact h m.product

namespace Chain
variable {q : Chain} {m : Profile} {x y z : ℕ}

/-- Starting from any positive realization, one shared shift suffices. -/
theorem realizes.short_shift (h : q.realizes m x y z) (hm : m.positive)
    (hp : m.sameParity) (hx : 0 < x) (hy : 0 < y) :
    ∃ j : ℕ, 0 < j ∧ j ≤ m.trials ∧
      primitive (x+j*q.a) (y+j*q.b) (z+j*q.d) := by
  obtain ⟨s,hs⟩ := h.scalars hm hx hy
  obtain ⟨j,hj,hL,hgood⟩ := ShiftSieve.short _ (h.valid hs hp)
  exact ⟨j,hj,hL,hs.primitive_of_allowed hm hgood⟩

theorem balanced.primitive_lift (h : q.balanced m) (hm : m.positive) (hp : m.sameParity) :
    ∃ x y z, 0 < x ∧ x ≤ (1+m.trials)*q.a ∧ 0 < y ∧ 0 < z ∧
      q.realizes m x y z ∧ primitive x y z := by
  obtain ⟨x,y,z,hx,hxa,hy,hz,e⟩ := h.lift hm
  obtain ⟨j,_,hj,hg⟩ := e.short_shift hm hp hx hy
  refine ⟨_,_,_,Nat.add_pos_left hx _,?_,Nat.add_pos_left hy _,Nat.add_pos_left hz _,
    e.shift j,hg⟩
  rw [add_mul,one_mul]
  exact Nat.add_le_add hxa (Nat.mul_le_mul_right _ hj)

def feasible (q : Chain) (m : Profile) : Prop :=
  ∃ x y z, 0 < x ∧ 0 < y ∧ 0 < z ∧ q.realizes m x y z ∧ q.reuses x y z ∧ primitive x y z

theorem primitive_spectrum (hm : m.positive) :
    q.feasible m ↔ q.balanced m ∧ q.admissible m ∧ m.sameParity := by
  constructor
  · rintro ⟨x,y,z,_,_,_,h,hr,hp⟩
    exact ⟨h.balance,h.reuse_iff.mp hr,h.parity hp⟩
  · rintro ⟨h,ha,hp⟩
    obtain ⟨x,y,z,hx,_,hy,hz,e,g⟩ := h.primitive_lift hm hp
    exact ⟨x,y,z,hx,hy,hz,e,e.reuse_iff.mpr ha,g⟩

theorem simultaneous_iff (q : Chain) :
    (∃ x y z, q.minimizes x y z) ↔ q.balanced q.minima ∧ q.minima.sameParity := by
  constructor
  · rintro ⟨x,y,z,h⟩
    obtain ⟨_,_,_,e,g⟩ := minimizes_iff.mp h
    exact ⟨e.balance,e.parity g⟩
  · rintro ⟨h,hp⟩
    obtain ⟨x,y,z,hx,_,hy,hz,e,g⟩ := h.primitive_lift q.minima_pos hp
    exact ⟨x,y,z,minimizes_iff.mpr ⟨hx,hy,hz,e,g⟩⟩

lemma scale_balance {k : ℕ} (hk : 0 < k) :
    q.balanced (m.scale k) ↔ q.balanced m := by
  unfold balanced Profile.scale
  simp only
  constructor <;> rintro ⟨h,g⟩
  · constructor <;> apply Nat.mul_left_cancel hk <;> linarith only [h,g]
  · constructor <;> linarith only [congrArg (fun n => k*n) h,congrArg (fun n => k*n) g]

lemma admissible.scale (h : q.admissible m) (k : ℕ) : q.admissible (m.scale k) :=
  ⟨dvd_mul_of_dvd_right h.1 k,dvd_mul_of_dvd_right h.2.1 k,
    dvd_mul_of_dvd_right h.2.2.1 k,dvd_mul_of_dvd_right h.2.2.2 k⟩

/-- Exact common multipliers when every face starts at its own minimum. -/
theorem uniform_iff (q : Chain) {k : ℕ} (hk : 0 < k) :
    q.feasible (q.minima.scale k) ↔ q.balanced q.minima ∧ (q.minima.sameParity ∨ 2 ∣ k) := by
  have ha : q.admissible q.minima := ⟨dvd_refl _,dvd_refl _,dvd_refl _,dvd_refl _⟩
  rw [primitive_spectrum (Profile.scale_pos q.minima_pos hk),scale_balance hk,
    Profile.scale_parity,and_iff_right (ha.scale k)]

end Chain
end
end Curvy.Companions
