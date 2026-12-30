module

public import Mathlib.Algebra.CubicDiscriminant
public import Mathlib.FieldTheory.SplittingField.Construction
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination

/-! # The integral roots in the splitting field of X³ − 4X + 1 -/

@[expose] public section
namespace Curvy.CubicField
open NumberField Polynomial
noncomputable section

def cubic : Cubic ℚ := ⟨1, 0, -4, 1⟩
def poly : ℚ[X] := cubic.toPoly
abbrev L := poly.SplittingField

instance numberField : NumberField L := NumberField.of_module_finite ℚ L
instance galois : IsGalois ℚ L := by
  have : Normal ℚ L := inferInstance
  exact ⟨⟩

def f {R : Type*} [CommRing R] (t : R) := t^3 - 4*t + 1

theorem aeval_poly {K : Type*} [Field K] [NumberField K] (t : K) :
    aeval t poly = f t := by
  simp [poly, cubic, Cubic.toPoly, f]
  ring

theorem disc : cubic.discr = 229 := by norm_num [cubic, Cubic.discr]

variable {K : Type*} [Field K] [NumberField K]

omit [NumberField K] in
private theorem integral {x : K} (h : f x = 0) : IsIntegral ℤ x := by
  refine ⟨(⟨1,0,-4,1⟩ : Cubic ℤ).toPoly, Cubic.monic_of_a_eq_one' .., ?_⟩
  simp [Cubic.toPoly]
  unfold f at h
  linear_combination h

/-- The numbering is arbitrary. All roots are integral, all three are used. -/
structure Frame (K : Type*) [Field K] [NumberField K] where
  r : Fin 3 → 𝓞 K
  factor : ∀ t : K, f t = (t - r 0) * (t - r 1) * (t - r 2)
  discriminant : ((r 0 - r 1) * (r 0 - r 2) * (r 1 - r 2))^2 = 229

theorem exists_frame (K : Type*) [Field K] [NumberField K] [IsSplittingField ℚ K poly] :
    Nonempty (Frame K) := by
  have ha : cubic.a ≠ 0 := by simp [cubic]
  obtain ⟨x,y,z,h⟩ := (Cubic.splits_iff_roots_eq_three ha).mp (IsSplittingField.splits K poly)
  have fac (t : K) : f t = (t-x)*(t-y)*(t-z) := by
    rw [← aeval_poly, aeval_def, ← eval_map, poly, ← Cubic.map_toPoly, Cubic.eq_prod_three_roots ha h]
    simp [cubic]
  let a : 𝓞 K := ⟨x, integral (by simp [fac])⟩
  let b : 𝓞 K := ⟨y, integral (by simp [fac])⟩
  let c : 𝓞 K := ⟨z, integral (by simp [fac])⟩
  refine ⟨⟨![a,b,c], fac, ?_⟩⟩
  have hd := Cubic.discr_eq_prod_three_roots ha h
  rw [disc] at hd
  apply RingOfIntegers.ext
  change (↑(((a-b)*(a-c)*(b-c))^2) : K) = ↑(229 : 𝓞 K)
  simp only [map_pow, map_sub, map_mul, map_ofNat]
  change ((x-y)*(x-z)*(y-z))^2 = (229 : K)
  simpa [cubic] using hd.symm

noncomputable def roots : Frame L := (exists_frame L).some

namespace Frame
variable (F : Frame K)

theorem root (i : Fin 3) : f (F.r i) = 0 := by
  apply RingOfIntegers.ext
  simp only [f, map_add, map_pow, map_sub, map_mul,
    map_ofNat, map_one, map_zero]
  change f (F.r i : K) = 0
  rw [F.factor]
  fin_cases i <;> simp

theorem split (x : 𝓞 K) : f x = (x-F.r 0)*(x-F.r 1)*(x-F.r 2) := by
  apply RingOfIntegers.ext
  simpa only [f, RingOfIntegers.coe_eq_algebraMap, map_add, map_pow, map_sub, map_mul,
    map_ofNat, map_one] using F.factor (x : K)

theorem separate {S : Type*} [CommRing S] [IsDomain S] (φ : 𝓞 K →+* S) (h : (229 : S) ≠ 0) :
    Function.Injective (fun i => φ (F.r i)) := by
  have hd := congrArg φ F.discriminant
  simp only [map_pow, map_sub, map_mul, map_ofNat] at hd
  have hn : (φ (F.r 0) - φ (F.r 1)) * (φ (F.r 0) - φ (F.r 2)) *
      (φ (F.r 1) - φ (F.r 2)) ≠ 0 := by intro he; rw [he] at hd; simp [h.symm] at hd
  simp only [ne_eq, mul_eq_zero, sub_eq_zero, not_or] at hn
  intro i j e
  fin_cases i <;> fin_cases j <;> simp_all

theorem inj : Function.Injective F.r :=
  F.separate (RingHom.id _) (by norm_num)

theorem moves (σ : Gal(K/ℚ)) (i : Fin 3) : ∃ j, F.r j = σ • F.r i := by
  have h : f (σ • F.r i) = 0 := by
    have e := congrArg (MulSemiringAction.toRingEquiv Gal(K/ℚ) (𝓞 K) σ) (F.root i)
    simp only [f, map_add, map_pow, map_sub, map_mul, map_ofNat, map_one, map_zero] at e
    exact e
  rw [F.split] at h
  simp only [mul_eq_zero, sub_eq_zero] at h
  rcases h with (h|h)|h
  · exact ⟨0,h.symm⟩
  · exact ⟨1,h.symm⟩
  · exact ⟨2,h.symm⟩

def perm (σ : Gal(K/ℚ)) : Equiv.Perm (Fin 3) :=
  Equiv.ofBijective (fun i => (F.moves σ i).choose) (Finite.injective_iff_bijective.mp (by
    intro i j h
    have e := congrArg F.r h
    rw [(F.moves σ i).choose_spec, (F.moves σ j).choose_spec] at e
    exact F.inj (MulAction.injective σ e)))

private theorem perm_apply (σ : Gal(K/ℚ)) (i : Fin 3) : F.r (F.perm σ i) = σ • F.r i :=
  (F.moves σ i).choose_spec

def action : Gal(K/ℚ) →* Equiv.Perm (Fin 3) where
  toFun := F.perm
  map_one' := by apply Equiv.ext; intro i; apply F.inj; simp [perm_apply]
  map_mul' := by intros; apply Equiv.ext; intro i; apply F.inj; simp [perm_apply, mul_smul]

theorem acted (σ : Gal(K/ℚ)) (i : Fin 3) : F.r (F.action σ i) = σ • F.r i :=
  F.perm_apply σ i

theorem faithful [IsSplittingField ℚ K poly] : Function.Injective F.action := by
  intro σ τ he
  have h : Algebra.adjoin ℚ (poly.rootSet K) ≤ σ.toAlgHom.equalizer τ.toAlgHom := by
    rw [Algebra.adjoin_le_iff]
    intro x hx
    obtain ⟨_,hx⟩ := mem_rootSet.mp hx
    rw [aeval_poly, F.factor] at hx
    simp only [mul_eq_zero, sub_eq_zero] at hx
    have h (i : Fin 3) : σ (F.r i : K) = τ (F.r i : K) := by
      have h' : σ • F.r i = τ • F.r i := by rw [← F.acted, ← F.acted, he]
      exact congrArg (fun y : 𝓞 K => (y : K)) h'
    rcases hx with (rfl|rfl)|rfl
    · exact h 0
    · exact h 1
    · exact h 2
  rw [IsSplittingField.adjoin_rootSet] at h
  exact AlgEquiv.ext fun x => (AlgHom.mem_equalizer σ.toAlgHom τ.toAlgHom x).mp (h Algebra.mem_top)

end Frame
end
end Curvy.CubicField
