module

public import Mathlib.Data.ZMod.Units
public import Mathlib.LinearAlgebra.Trace

/-! # Invariant means on the primitive residual characters

At an odd level N the injective characters form a torsor for the units
of ZMod N. Choosing a reference character identifies this torsor with
the unit group. The normalized mean is unchanged by this choice and by
pullback to finer levels.
-/

@[expose] public section

namespace Curvy.PrimitiveAverage

variable {G H : Type*} [Group G] [Group H]

def translate (g : G) (f : G → ℚ) (x : G) : ℚ := f (g*x)

/-- Only the constant functions are invariant under the translations. -/
theorem fixed_iff (f : G → ℚ) :
    (∀ g, translate g f = f) ↔ ∀ x, f x = f 1 := by
  constructor
  · intro h x
    simpa [translate] using congrFun (h x) 1
  · intro h g
    funext x
    exact (h _).trans (h _).symm

variable [Fintype G]

/-- Normalized counting measure as a rational linear functional. -/
noncomputable def mean (G : Type*) [Fintype G] : (G → ℚ) →ₗ[ℚ] ℚ :=
  (Fintype.card G : ℚ)⁻¹ • ∑ x : G, LinearMap.proj (R := ℚ) (φ := fun _ : G => ℚ) x

omit [Group G] in
theorem mean_apply (f : G → ℚ) :
    mean G f = (Fintype.card G : ℚ)⁻¹ * ∑ x, f x := by simp [mean, LinearMap.sum_apply]

theorem mean_one : mean G (fun _ => 1) = 1 := by
  have h : (Fintype.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [mean_apply]
  simp [h]

theorem mean_translate (g : G) (f : G → ℚ) : mean G (translate g f) = mean G f := by
  rw [mean_apply, mean_apply, show ∑ x, translate g f x = ∑ x, f x from Equiv.sum_comp (Equiv.mulLeft g) f]

/-- Averaging the translates projects every observable to its mean. -/
theorem average_translates (f : G → ℚ) :
    (Fintype.card G : ℚ)⁻¹ • (∑ g : G, translate g f) = fun _ => mean G f := by
  funext x
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, mean_apply]
  rw [show ∑ g, translate g f x = ∑ g, f g from Equiv.sum_comp (Equiv.mulRight x) f]

/-- Uniqueness uses only normalization and invariance under every unit. -/
theorem unique_mean (L : (G → ℚ) →ₗ[ℚ] ℚ) (h1 : L (fun _ => 1) = 1)
    (ht : ∀ g f, L (translate g f) = L f) : L = mean G := by
  have hn : (Fintype.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext1 f
  have h := congrArg L (average_translates f)
  rw [map_smul, map_sum] at h
  simp only [ht, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, smul_eq_mul,
    inv_mul_cancel_left₀ hn] at h
  rw [show (fun _ : G => mean G f) = mean G f • (fun _ => (1 : ℚ)) by ext x; simp,
    map_smul, h1, smul_eq_mul, mul_one] at h
  exact h

theorem mean_projection_trace :
    LinearMap.trace ℚ _ ((mean G).smulRight (fun _ => 1)) = 1 := by
  rw [LinearMap.trace_smulRight, mean_one]

/-- Pullback along a surjection of finite groups preserves the mean. -/
theorem mean_pullback [Fintype H] (r : G →* H) (hr : Function.Surjective r) (f : H → ℚ) :
    mean G (f ∘ r) = mean H f := by
  let pull : (H → ℚ) →ₗ[ℚ] (G → ℚ) :=
    { toFun := fun u => u ∘ r, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have he : (mean G).comp pull = mean H := by
    apply unique_mean
    · exact mean_one
    · intro h u
      obtain ⟨g, rfl⟩ := hr h
      change mean G (translate (r g) u ∘ r) = mean G (u ∘ r)
      rw [show translate (r g) u ∘ r = translate g (u ∘ r) by funext x; simp [translate]]
      exact mean_translate g _
  exact LinearMap.congr_fun he f

/-- In particular the primitive means form a compatible family throughout
the tower indexed by divisibility. -/
theorem units_refine {m n : ℕ} [NeZero m] [NeZero n] (h : m ∣ n) (f : (ZMod m)ˣ → ℚ) :
    mean (ZMod n)ˣ (f ∘ ZMod.unitsMap h) = mean (ZMod m)ˣ f :=
  mean_pullback _ (ZMod.unitsMap_surjective h) f

/-- If a prime divides the level, raising a primitive character to that
power leaves the primitive locus. -/
theorem prime_power_leaves_units {n p : ℕ} [NeZero n] (hp : p.Prime) (hd : p ∣ n)
    (u : (ZMod n)ˣ) : ¬ IsUnit ((p : ZMod n) * u.val) := by
  intro h
  have hcop := (ZMod.isUnit_iff_coprime p n).1 (isUnit_of_mul_isUnit_left h)
  exact (hp.coprime_iff_not_dvd.mp hcop) hd

/-- Among the positive odd integer powers, only one preserves the primitive
locus simultaneously at every odd level. -/
theorem global_odd_power_iff_one {k : ℕ} (hk : Odd k) :
    (∀ n : ℕ, Odd n → IsUnit (k : ZMod n)) ↔ k = 1 := by
  constructor
  · intro h
    by_contra he
    obtain ⟨t, ht⟩ := hk
    have : Fact (1 < k) := ⟨by omega⟩
    have hu := h k ⟨t, ht⟩
    have : (0 : ZMod k) = 1 := by simpa only [ZMod.natCast_self, isUnit_zero_iff] using hu
    exact zero_ne_one this
  · rintro rfl n _
    simp

end Curvy.PrimitiveAverage
