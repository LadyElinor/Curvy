module

public import Curvy.ReturnClasses.JointDeterminant

/-! # Reduction and averaging of marked returns

Reduction is a cochain map. When the first mark is held fixed, each
coarse match has exactly one matching lift of the second mark. This
gives the normalized averaging formula for every refinement at once.
-/

@[expose] public section
namespace Curvy.ReturnClasses.Resolution
open Geometry
noncomputable section

variable (p : ℕ) {d e f : ℕ} (h : d ≤ e)

def lower : Cell p e →+* Cell p d := ZMod.castHom (pow_dvd_pow p h) _

def down : Raw p e →+* Raw p d := lower p (Nat.succ_le_succ h)

theorem marked_square (u : ℕ) (i : Raw p e) :
    down p h ((p : Raw p e) * (i+u)) = (p : Raw p d) * (down p h i + u) := by
  rw [map_mul, map_add, map_natCast, map_natCast]

theorem reduce_invisible (k : Invisible p e) : down p h k.val ∈ Invisible p d := by
  change (p : Raw p d) * down p h k.val = 0
  have hk : (p : Raw p e) * k.val = 0 := k.property
  rw [← map_natCast (down p h), ← map_mul, hk, map_zero]

def degree0 : Raw p e × Invisible p e →+ Raw p d × Invisible p d where
  toFun x := (down p h x.1, ⟨down p h x.2.val, reduce_invisible p h x.2⟩)
  map_zero' := by ext <;> simp
  map_add' := by intros; ext <;> simp

def degree1 : Raw p e × Raw p e →+ Raw p d × Raw p d :=
  (down p h).toAddMonoidHom.prodMap (down p h).toAddMonoidHom

theorem cochain (x : Raw p e × Invisible p e) :
    degree1 p h (boundary p e x) = boundary p d (degree0 p h x) := by
  change (down p h x.1, down p h (x.1 + x.2.val)) = (_, down p h x.1 + down p h x.2.val)
  rw [map_add]
  rfl

variable [NeZero p]

def onH : H p e →+ H p d :=
  (coord p d).symm.toAddMonoidHom.comp
    ((lower p h).toAddMonoidHom.comp (coord p e).toAddMonoidHom)

theorem coordinate (x : H p e) : coord p d (onH p h x) = lower p h (coord p e x) := by
  simp [onH]

theorem descend (x : Raw p e × Raw p e) :
    onH p h (QuotientAddGroup.mk' (boundary p e).range x) =
      QuotientAddGroup.mk' (boundary p d).range (degree1 p h x) := by
  apply (coord p d).injective
  rw [coordinate]
  change lower p h (residue p e (x.2 - x.1)) = residue p d (down p h x.2 - down p h x.1)
  rw [← map_sub]
  obtain ⟨n,hn⟩ := ZMod.natCast_zmod_surjective (x.2 - x.1)
  rw [← hn, map_natCast, map_natCast, map_natCast, map_natCast]

theorem marks (u v : ℕ) : onH p h (slot p e u v) = slot p d u v := by
  apply (coord p d).injective
  rw [coordinate, coord_slot, coord_slot, map_sub, map_natCast, map_natCast]

theorem onto : Function.Surjective (onH p h) := by
  intro x
  obtain ⟨y,hy⟩ := ZMod.castHom_surjective (pow_dvd_pow p h) (coord p d x)
  refine ⟨(coord p e).symm y, (coord p d).injective ?_⟩
  rw [coordinate, AddEquiv.apply_symm_apply]
  exact hy

theorem identity (x : H p d) : onH p (le_refl d) x = x := by
  apply (coord p d).injective
  rw [coordinate]
  obtain ⟨i,hi⟩ := ZMod.natCast_zmod_surjective (coord p d x)
  rw [← hi, map_natCast]

theorem compose (g : e ≤ f) (x : H p f) :
    onH p h (onH p g x) = onH p (h.trans g) x := by
  apply (coord p d).injective
  rw [coordinate, coordinate, coordinate]
  obtain ⟨i,hi⟩ := ZMod.natCast_zmod_surjective (coord p f x)
  rw [← hi, map_natCast, map_natCast, map_natCast]

variable (d k u v : ℕ)

omit [NeZero p] in
theorem match_down (j : ℕ) (hj : u ≡ v+j*p^d [MOD p^(d+k)]) : u ≡ v [MOD p^d] := by
  have h := hj.of_dvd (pow_dvd_pow p (Nat.le_add_right d k))
  exact h.trans (by simp [Nat.ModEq])

/-- Each coarse match lifts to a single residue in the refined fiber. -/
theorem unique_lift (h : u ≡ v [MOD p^d]) :
    ∃! j : ℕ, j < p^k ∧ u ≡ v+j*p^d [MOD p^(d+k)] := by
  obtain ⟨n,hn⟩ := ZMod.natCast_zmod_surjective ((u : Cell p (d+k)) - (v : Cell p (d+k)))
  have hn' : p^d ∣ n := by
    rw [← ZMod.natCast_eq_zero_iff, ← map_natCast (lower p (Nat.le_add_right d k)),
      hn, map_sub, map_natCast, map_natCast, sub_eq_zero, ZMod.natCast_eq_natCast_iff]
    exact h
  obtain ⟨a,rfl⟩ := hn'
  have hm : u ≡ v+a*p^d [MOD p^(d+k)] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.mul_comm a, Nat.cast_add, hn, add_sub_cancel]
  have he : u ≡ v+(a%p^k)*p^d [MOD p^(d+k)] := by
    refine hm.trans ?_
    rw [Nat.add_comm d, pow_add]
    exact ((Nat.mod_modEq a (p^k)).symm.mul_right' (p^d)).add_left v
  have hp : 0 < p^k := pow_pos (Nat.pos_of_ne_zero (NeZero.ne p)) _
  refine ⟨a%p^k, ⟨Nat.mod_lt _ hp, he⟩, ?_⟩
  rintro j ⟨hj,hj'⟩
  have hmul := Nat.ModEq.add_left_cancel' v (hj'.symm.trans he)
  rw [Nat.add_comm d, pow_add] at hmul
  exact (Nat.ModEq.mul_right_cancel' (pow_ne_zero d (NeZero.ne p)) hmul).eq_of_lt_of_lt
    hj (Nat.mod_lt _ hp)

theorem average :
    pairing p d u v = (∑ j ∈ Finset.range (p^k), pairing p (d+k) u (v+j*p^d)) / (p : ℝ)^k := by
  simp only [pairing_eq]
  by_cases h : u ≡ v [MOD p^d]
  · obtain ⟨j,⟨hj,he⟩,hu⟩ := unique_lift p d k u v h
    rw [ite_eq_left h, Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj)]
    · rw [ite_eq_left he, pow_add, mul_div_cancel_right₀ _ (pow_ne_zero k
        (Nat.cast_ne_zero.mpr (NeZero.ne p)))]
    · intro i hi hij
      exact ite_eq_right (fun hi' => hij (hu i ⟨Finset.mem_range.mp hi, hi'⟩))
  · rw [ite_eq_right h, Finset.sum_eq_zero, zero_div]
    exact fun i _ => ite_eq_right (fun hi => h (match_down p d k u v i hi))

theorem average_joint :
    Joint.extract p (Joint.joint p d u v) =
      (∑ j ∈ Finset.range (p^k), Joint.extract p (Joint.joint p (d+k) u (v+j*p^d))) /
        (p : ℝ)^k := by
  simp only [Joint.recover, average p d k u v]

end
end Curvy.ReturnClasses.Resolution
