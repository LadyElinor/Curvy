module

public import Curvy.DyadicResidues
import Mathlib.Tactic.Ring

/-! # Coefficient maps between successive dyadic root levels

An observable on the phase of a chosen radical is a function on the residue
digit at that depth. Pullback along reduction repeats the value on each of
the two lifts. Averaging the two lifts gives the normalized transfer.
-/

@[expose] public section

namespace Curvy.RootTowerCoefficients

abbrev Digit (n : ℕ) := ZMod (2 ^ n)
abbrev E (n : ℕ) := Digit n → ℝ

/-- Forget the last binary digit of a compatible branch. -/
def reduction (n : ℕ) : Digit (n + 1) →+* Digit n :=
  ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ n)) _

/-- Representative with new digit zero. -/
def low (n : ℕ) (x : Digit n) : Digit (n + 1) := (x.val : Digit (n + 1))
/-- Representative with new digit one. -/
def high (n : ℕ) (x : Digit n) : Digit (n + 1) := ((x.val + 2 ^ n : ℕ) : Digit (n + 1))

private theorem reduction_low (n : ℕ) (x : Digit n) : reduction n (low n x) = x := by
  simp [low]

private theorem reduction_high (n : ℕ) (x : Digit n) : reduction n (high n x) = x := by
  rw [high, map_natCast, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_self, add_zero]

/-- The chosen representatives enumerate both residues over a coarse digit. -/
theorem fiber_pair (n : ℕ) (y : Digit (n + 1)) :
    y = low n (reduction n y) ∨ y = high n (reduction n y) := by
  have hred : (reduction n y).val = y.val % 2 ^ n := by
    conv_lhs => rw [← ZMod.natCast_zmod_val y]
    rw [map_natCast, ZMod.val_natCast]
  have hy := ZMod.val_lt y
  change y.val < 2 ^ (n + 1) at hy
  have hybound := hy.trans_eq (pow_succ 2 n)
  by_cases h : y.val < 2 ^ n
  · left
    rw [low, hred, Nat.mod_eq_of_lt h, ZMod.natCast_zmod_val]
  · right
    have hle : 2 ^ n ≤ y.val := Nat.le_of_not_lt h
    have hlt : y.val - 2 ^ n < 2 ^ n := by omega
    rw [high, hred, Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt hlt, Nat.sub_add_cancel hle,
      ZMod.natCast_zmod_val]

theorem lifts_ne (n : ℕ) (x : Digit n) : low n x ≠ high n x := by
  have hpos : 0 < 2 ^ n := pow_pos (by decide) n
  have hx := ZMod.val_lt x
  change x.val < 2 ^ n at hx
  have hh : x.val + 2 ^ n < 2 ^ (n + 1) := by rw [pow_succ]; omega
  have hl : x.val < 2 ^ (n + 1) := by omega
  intro heq
  have hv := congrArg ZMod.val heq
  rw [low, high, ZMod.val_natCast_of_lt hl, ZMod.val_natCast_of_lt hh] at hv
  omega

/-- The maps are real-linear on the functions on each finite fiber. -/
def refine (n : ℕ) : E n →ₗ[ℝ] E (n + 1) where
  toFun f := fun y ↦ f (reduction n y)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Transfer with respect to the uniform probability on each two-point fiber. -/
noncomputable def average (n : ℕ) : E (n + 1) →ₗ[ℝ] E n where
  toFun f := fun x ↦ (f (low n x) + f (high n x)) / 2
  map_add' f g := by funext x; dsimp; ring
  map_smul' c f := by funext x; dsimp; ring

@[simp] theorem average_refine (n : ℕ) (f : E n) : average n (refine n f) = f := by
  funext x
  change (f (reduction n (low n x)) + f (reduction n (high n x))) / 2 = _
  rw [reduction_low, reduction_high]
  ring

/-- Transfer is unchanged by translating the chosen identification of each
radical torsor with its digit group. Translation permutes the two children. -/
theorem average_translate (n : ℕ) (f : E (n + 1)) (t : Digit (n + 1)) (x : Digit n) :
    average n (fun y ↦ f (y + t)) x = average n f (x + reduction n t) := by
  let y := low n x + t
  let z := high n x + t
  let a := x + reduction n t
  have hy : reduction n y = a := by simp [y, a, reduction_low]
  have hz : reduction n z = a := by simp [z, a, reduction_high]
  have hne : y ≠ z := fun h ↦ lifts_ne n x (add_right_cancel h)
  have hyl := fiber_pair n y
  have hzl := fiber_pair n z
  rw [hy] at hyl
  rw [hz] at hzl
  change (f y + f z) / 2 = (f (low n a) + f (high n a)) / 2
  rcases hyl with hyl | hyl <;> rcases hzl with hzl | hzl
  · exact (hne (hyl.trans hzl.symm)).elim
  · rw [hyl, hzl]
  · rw [hyl, hzl, add_comm]
  · exact (hne (hyl.trans hzl.symm)).elim

/-- The complementary coefficient has mean zero on each fiber. -/
noncomputable def detail (n : ℕ) (f : E (n + 1)) : E (n + 1) := f - refine n (average n f)

theorem split (n : ℕ) (f : E (n + 1)) :
    f = refine n (average n f) + detail n f ∧ average n (detail n f) = 0 := by
  constructor
  · simp [detail]
  · simp [detail]

/-- The decomposition into a coarse observable and a fiberwise mean-zero
observable is unique. -/
theorem split_unique (n : ℕ) {f h : E (n + 1)} {g : E n}
    (hs : f = refine n g + h) (hh : average n h = 0) :
    g = average n f ∧ h = detail n f := by
  have hg : average n f = g := by rw [hs, map_add, average_refine, hh, add_zero]
  exact ⟨hg.symm, by rw [detail, hg, hs]; simp⟩

/-- Pullback by multiplication by 2ᵐ on the finite residue level. -/
def forward (n m : ℕ) : E n →ₗ[ℝ] E n where
  toFun f := fun x ↦ f (2 ^ m * x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem forward_refine (n m : ℕ) (f : E n) :
    forward (n + 1) m (refine n f) = refine n (forward n m f) := by
  funext y
  change f (reduction n (2 ^ m * y)) = f (2 ^ m * reduction n y)
  rw [map_mul, map_pow, show reduction n 2 = 2 from map_ofNat _ _]

private theorem double_high (n : ℕ) (x : Digit n) :
    2 * high n x = 2 * low n x := by
  have hz : ((2 : Digit (n + 1)) ^ n) * 2 = 0 := by
    rw [← pow_succ]
    exact_mod_cast ZMod.natCast_self (2 ^ (n + 1))
  rw [high, low, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, mul_add, mul_comm 2 (_ ^ n), hz,
    add_zero]

/-- The return maps both children of a coarse digit to the same residue, so
its action on the quotient of fine observables by coarse observables is zero. -/
theorem forward_one_factors (n : ℕ) (f : E (n + 1)) :
    ∃ g : E n, forward (n + 1) 1 f = refine n g := by
  refine ⟨fun x ↦ f (2 * low n x), ?_⟩
  funext y
  change f (2 ^ 1 * y) = f (2 * low n (reduction n y))
  rw [pow_one]
  rcases fiber_pair n y with h | h
  · exact congrArg (fun z ↦ f (2 * z)) h
  · conv_lhs => rw [h]
    rw [double_high]

/-- Every strictly positive repetition factors through the preceding level. -/
theorem forward_factors (n m : ℕ) (hm : 0 < m) (f : E (n + 1)) :
    ∃ g : E n, forward (n + 1) m f = refine n g := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨g, hg⟩ := forward_one_factors n (forward (n + 1) k f)
  refine ⟨g, ?_⟩
  rw [← hg]
  funext x
  change f (2 ^ (k + 1) * x) = f (2 ^ k * (2 ^ 1 * x))
  rw [pow_succ (2 : Digit (n + 1)) k, pow_one, mul_assoc]

/-- Transfer is a left inverse of refinement, but cannot intertwine the
forward returns on arbitrary fine functions. The obstruction occurs at level 1. -/
theorem average_forward_counterexample :
    ∃ f : E 1, average 0 (forward 1 1 f) ≠ forward 0 1 (average 0 f) := by
  let f : E 1 := fun x ↦ if x = 0 then 1 else 0
  refine ⟨f, fun h ↦ ?_⟩
  have hx := congrFun h 0
  change (f (2 ^ 1 * low 0 0) + f (2 ^ 1 * high 0 0)) / 2 =
    (f (low 0 (2 ^ 1 * 0)) + f (high 0 (2 ^ 1 * 0))) / 2 at hx
  norm_num [low, high, f, Digit, show (2 : ZMod 2) = 0 by decide,
    show (1 : ZMod 2) ≠ 0 by decide] at hx
  exact hx (by decide)

end Curvy.RootTowerCoefficients
