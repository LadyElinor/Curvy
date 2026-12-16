module

public import Curvy.ResidueTransfer
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # A finite additive complex for one residue return

On A = ℤ/(p^(d+1)) use the dilation underlying Geometry.pull. A common
translation and a discrepancy killed by one return give the boundaries
(t,t+k). The cokernel remembers the difference modulo p^d. We keep this
finite abelian group before taking complex-valued functions on its points.
-/

@[expose] public section
namespace Curvy.ReturnClasses
open Geometry
noncomputable section

variable (p d : ℕ)

abbrev Raw := Cell p (d+1)

/-- The label map of one forward return, before the half-density weight. -/
def dilation : Raw p d →+ Raw p d where
  toFun x := (p : Raw p d) * x
  map_zero' := mul_zero _
  map_add' := mul_add _

abbrev Invisible := (dilation p d).ker

def boundary : Raw p d × Invisible p d →+ Raw p d × Raw p d where
  toFun x := (x.1,x.1 + x.2.val)
  map_zero' := by simp
  map_add' := by intro x y; simp [add_add_add_comm]

theorem degree_zero : Function.Injective (boundary p d) := by
  rintro ⟨x,k⟩ ⟨y,l⟩ h
  change (x,x+k.val) = (y,y+l.val) at h
  obtain ⟨rfl,he⟩ := Prod.mk.inj h
  rw [Subtype.ext (add_left_cancel he : k.val = l.val)]

/-- Dilation descends since it acts on both cochain groups by p-fold addition. -/
theorem chain_map (x : Raw p d × Invisible p d) :
    boundary p d (p • x) = p • boundary p d x := map_nsmul _ _ _

abbrev H := (Raw p d × Raw p d) ⧸ (boundary p d).range

def residue : Raw p d →+* Cell p d :=
  ZMod.castHom (pow_dvd_pow p (Nat.le_succ d)) _

def difference : Raw p d × Raw p d →+ Cell p d where
  toFun x := residue p d (x.2 - x.1)
  map_zero' := by simp
  map_add' := by intro x y; simp [add_sub_add_comm]

variable [NeZero p]

theorem invisible_iff (k : Raw p d) : k ∈ Invisible p d ↔ residue p d k = 0 := by
  obtain ⟨j,rfl⟩ := ZMod.natCast_zmod_surjective k
  change (p : Raw p d) * j = 0 ↔ _
  rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff, map_natCast, ZMod.natCast_eq_zero_iff,
    pow_succ', Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero (NeZero.ne p))]

theorem range_eq_ker : (boundary p d).range = (difference p d).ker := by
  ext x
  change (∃ y, boundary p d y = x) ↔ residue p d (x.2 - x.1) = 0
  constructor
  · rintro ⟨⟨t,k⟩,rfl⟩
    change residue p d (t+k.val-t) = 0
    rw [add_sub_cancel_left]
    exact (invisible_iff p d k.val).mp k.property
  · intro he
    refine ⟨(x.1,⟨x.2-x.1,(invisible_iff p d _).mpr he⟩),?_⟩
    change (x.1,x.1+(x.2-x.1)) = x
    rw [add_sub_cancel,Prod.mk.eta]

omit [NeZero p] in
theorem onto : Function.Surjective (difference p d) := by
  intro x
  obtain ⟨y,hy⟩ := ZMod.castHom_surjective (pow_dvd_pow p (Nat.le_succ d)) x
  refine ⟨(0,y),?_⟩
  change residue p d (y-0) = x
  rw [sub_zero]
  exact hy

/-- The isomorphism is induced by difference, with no choice of a base label. -/
def coord : H p d ≃+ Cell p d :=
  (QuotientAddGroup.quotientAddEquivOfEq (range_eq_ker p d)).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (difference p d) (onto p d))

def slot (u v : ℕ) : H p d :=
  QuotientAddGroup.mk' (boundary p d).range ((u : Raw p d),(v : Raw p d))

theorem coord_slot (u v : ℕ) : coord p d (slot p d u v) = (v : Cell p d) - u := by
  change residue p d ((v : Raw p d) - u) = _
  rw [map_sub,map_natCast,map_natCast]

theorem slot_zero (u v : ℕ) : slot p d u v = 0 ↔ u ≡ v [MOD p^d] := by
  rw [← (coord p d).injective.eq_iff,coord_slot,map_zero,sub_eq_zero,eq_comm,
    ZMod.natCast_eq_natCast_iff]

theorem slot_zero_left (v : ℕ) : slot p d 0 v = 0 ↔ p^d ∣ v := by
  rw [slot_zero, Nat.ModEq.comm, Nat.modEq_zero_iff_dvd]

theorem cancel_middle (x y z : ℕ) : slot p d (x+y) (y+z) = slot p d x z := by
  apply (coord p d).injective
  rw [coord_slot,coord_slot,Nat.cast_add,Nat.cast_add]
  abel

theorem order : Nat.card (H p d) = p^d := by
  rw [Nat.card_congr (coord p d).toEquiv,Nat.card_eq_fintype_card,ZMod.card]

/-- The return of a class is computed on either cochain representative. -/
theorem slot_return (u v : ℕ) : p • slot p d u v = slot p d (p*u) (p*v) := by
  apply (coord p d).injective
  rw [map_nsmul,coord_slot,coord_slot,nsmul_eq_mul,mul_sub,Nat.cast_mul,Nat.cast_mul]

/-- Any additive readout in a characteristic-zero vector space loses this group. -/
theorem complex_vanish (f : H p d →+ ℂ) (x : H p d) : f x = 0 := by
  have hz : (p^d : ℕ) • x = 0 := by
    apply (coord p d).injective
    rw [map_nsmul,map_zero,nsmul_eq_mul,ZMod.natCast_self,zero_mul]
  have h := congrArg f hz
  rw [map_nsmul,map_zero,nsmul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr (NeZero.ne _))

end
end Curvy.ReturnClasses
