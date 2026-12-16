module

public import Curvy.PrimeWindow.Cubes

/-! # The one-sided criterion on integer blocks

The only arithmetic samples needed are the first n layers of (n³)!.
All window starts and sample indices in CubeWindows are natural numbers.
The exponent allowance may shrink and the initial threshold may grow.
-/

@[expose] public section
namespace Curvy.PrimeWindow
open Real Filter
noncomputable section

def cubeBlock (ε : ℝ) (R : ℕ) : Prop :=
  ∀ n : ℕ, R ≤ n → n^2 ≤ R^3 → -cube n ≤ (n:ℝ)^2 * (n:ℝ)^ε

def CubeWindows : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ R₀ : ℕ, 1 ≤ R₀ → ∃ R ≥ R₀, cubeBlock ε R

variable {n R : ℕ} {ε y : ℝ}

private theorem square_power (x : ℝ) (h : 0 ≤ x) (a : ℝ) :
    (x^2)^a = x^(2*a) := by
  simpa using (rpow_natCast_mul h 2 a).symm

private theorem square_top (x : ℝ) (h : 0 ≤ x) :
    (x^2)^((3:ℝ)/2) = x^3 := by
  rw [square_power x h]
  norm_num

private theorem from_real (hn : 4 ≤ n) (hl : (n:ℝ)^2 ≤ y) (hu : y ≤ ((n:ℝ)+1)^2)
    (he : 0 < ε)
    (ha : 2 * (n:ℝ)^(ε/2) + 64 * (1 + log n) ≤ (n:ℝ)^ε)
    (hg : remainder y ≤ y^((1:ℝ)/2+ε/6)) :
    -cube n ≤ (n:ℝ)^2 * (n:ℝ)^ε := by
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have hy : 0 < y := by nlinarith
  have h₁ : √y ≤ 2*(n:ℝ) := sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
  have h₂ : y ≤ (n:ℝ)^3 := by nlinarith [mul_le_mul_of_nonneg_right hn' (sq_nonneg (n:ℝ))]
  have h₃ : y^(ε/6) ≤ (n:ℝ)^(ε/2) := by
    apply (rpow_le_rpow hy.le h₂ (by positivity : 0 ≤ ε/6)).trans_eq
    rw [← rpow_natCast_mul hp.le]
    push_cast
    ring_nf
  rw [rpow_add hy,← sqrt_eq_rpow] at hg
  have hb := mul_le_mul_of_nonneg_left (hg.trans
    (mul_le_mul h₁ h₃ (by positivity) (by positivity))) hp.le
  have hc := (abs_le.mp (cube_comparison (by omega : 0 < n) hl hu)).1
  linarith only [hb,hc,mul_le_mul_of_nonneg_left ha (sq_nonneg (n:ℝ))]

private theorem to_real (hn : 0 < n) (hl : (n:ℝ)^2 ≤ y) (hu : y ≤ ((n:ℝ)+1)^2)
    (he : 0 < ε)
    (ha : 2 * (n:ℝ)^ε + 64 * (1 + log n) ≤ (n:ℝ)^(2*ε))
    (hc : -cube n ≤ (n:ℝ)^2 * (n:ℝ)^ε) :
    remainder y ≤ y^((1:ℝ)/2+ε) := by
  have hp : (0:ℝ) < n := by positivity
  have hy : 0 < y := (sq_pos_of_pos hp).trans_le hl
  have h₁ := (abs_le.mp (cube_comparison hn hl hu)).2
  have h₂ := mul_le_mul_of_nonneg_left ha (sq_nonneg (n:ℝ))
  have h₃ : 0 ≤ (n:ℝ)^2 * (n:ℝ)^ε := by positivity
  have h₄ : remainder y ≤ n*(n:ℝ)^(2*ε) := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [h₁,h₂,h₃,hc]
  apply h₄.trans
  rw [rpow_add hy,← sqrt_eq_rpow,← square_power _ hp.le]
  exact mul_le_mul ((le_sqrt hp.le hy.le).mpr hl)
    (rpow_le_rpow (by positivity) hl he.le) (by positivity) (by positivity)

theorem cube_windows_of_upper (h : Upper) : CubeWindows := by
  intro ε he R₀ h₀
  obtain ⟨K,hK⟩ := eventually_atTop.mp (cube_allowance he)
  let L := max (max K 4) R₀
  have hl : 4 ≤ L := (le_max_right _ _).trans (le_max_left _ _)
  have hl' : (4:ℝ) ≤ L := by exact_mod_cast hl
  obtain ⟨Y,hY,hw⟩ := h (ε/6) (by positivity) ((L:ℝ)^2) (by nlinarith)
  have hy : 1 ≤ Y := by nlinarith
  let R := ⌊√Y⌋₊
  have hr : L ≤ R := Nat.le_floor ((le_sqrt (by positivity) (by linarith)).mpr hY)
  have hR : (R:ℝ)^2 ≤ Y :=
    (le_sqrt (by positivity) (by linarith)).mp (Nat.floor_le (sqrt_nonneg _))
  have hR' : Y ≤ ((R:ℝ)+1)^2 :=
    (sqrt_le_iff.mp (Nat.lt_floor_add_one (√Y)).le).2
  refine ⟨R,(le_max_right _ _).trans hr,fun n hn ht => ?_⟩
  have hn' := hr.trans hn
  have nh : 4 ≤ n := hl.trans hn'
  have ha := hK n (((le_max_left _ _).trans (le_max_left _ _)).trans hn')
  have hnr : (R:ℝ) ≤ n := by exact_mod_cast hn
  have hu : max Y ((n:ℝ)^2) ≤ ((n:ℝ)+1)^2 :=
    max_le (hR'.trans (by gcongr)) (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
  have hz : (n:ℝ)^2 ≤ Y^((3:ℝ)/2) := by
    apply (show (n:ℝ)^2 ≤ (R:ℝ)^3 by exact_mod_cast ht).trans
    rw [← square_top _ (Nat.cast_nonneg R)]
    exact rpow_le_rpow (sq_nonneg _) hR (by norm_num)
  have hz' : Y ≤ Y^((3:ℝ)/2) :=
    (rpow_one Y).symm.le.trans (rpow_le_rpow_of_exponent_le hy (by norm_num))
  exact from_real nh (le_max_right _ _) hu he ha
    (hw _ ⟨le_max_left _ _,max_le hz' hz⟩)

/-- Transfer *every* sufficiently late passing block, including the two ends,
to an entire real interval. The threshold is independent of the block. -/
theorem block_transfer (he : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, cubeBlock ε R →
      ∀ y ∈ Set.Icc ((R:ℝ)^2) ((R:ℝ)^3), remainder y ≤ y^((1:ℝ)/2+ε) := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp (cube_allowance (show 0 < 2*ε by positivity))
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop K] with R hr hkr
  intro hc y hy
  let n := ⌊√y⌋₊
  have hy0 := (sq_nonneg _).trans hy.1
  have hn : R ≤ n := Nat.le_floor ((le_sqrt (by positivity) hy0).mpr hy.1)
  have hl : (n:ℝ)^2 ≤ y := (le_sqrt (by positivity) hy0).mp (Nat.floor_le (sqrt_nonneg _))
  have hu : y ≤ ((n:ℝ)+1)^2 := (sqrt_le_iff.mp (Nat.lt_floor_add_one (√y)).le).2
  have ht : n^2 ≤ R^3 := by exact_mod_cast hl.trans hy.2
  have ha := hK n (hkr.trans hn)
  rw [show 2*ε/2 = ε by ring] at ha
  exact to_real (hr.trans hn) hl hu he ha (hc n hn ht)

theorem upper_iff_cubes : Upper ↔ CubeWindows := by
  refine ⟨cube_windows_of_upper,?_⟩
  intro h ε he Y₀ h₀
  obtain ⟨K,hK⟩ := eventually_atTop.mp (block_transfer he)
  obtain ⟨R,hR,hc⟩ := h ε he (max (max 1 K) ⌈Y₀⌉₊)
    (le_max_of_le_left (le_max_left _ _))
  have hR' := (le_max_left _ _).trans hR
  have hl : Y₀ ≤ R := (Nat.le_ceil Y₀).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hR))
  refine ⟨(R:ℝ)^2, by nlinarith, ?_⟩
  rw [square_top _ (Nat.cast_nonneg R)]
  exact hK R ((le_max_right _ _).trans hR') hc

theorem rh_of_cubes (h : CubeWindows) : RiemannHypothesis :=
  rh_of_upper (upper_iff_cubes.mpr h)

end
end Curvy.PrimeWindow
