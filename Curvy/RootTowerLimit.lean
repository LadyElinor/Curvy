module

public import Curvy.KummerClasses
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Root depth and fixed-point localization

Reduction modulo pⁿ sees a set only through its image at that depth. We
calculate the Haar mass of the full preimage of the observed displacement
tube, and distinguish the two orders of observation and localization. We
also test the fiber averages against all level-n observables.
-/

@[expose] public section

namespace Curvy.RootTowerLimit

open MeasureTheory Filter
open scoped Topology

variable {p : ℕ} [Fact p.Prime]

/-- The tube of p-adic integers congruent to zero modulo pʲ. -/
def tube (p : ℕ) [Fact p.Prime] (j : ℕ) : Set ℤ_[p] :=
  {x | (p : ℤ_[p]) ^ j ∣ x}

/-- Lift the image of the tube at observation depth n back to ℤₚ. -/
noncomputable def visibleTube (p : ℕ) [Fact p.Prime] (n j : ℕ) : Set ℤ_[p] :=
  (PadicInt.toZModPow n) ⁻¹' ((PadicInt.toZModPow n) '' tube p j)

/-- Observing a tube at finite depth retains precisely the smaller depth. -/
theorem visibleTube_eq (n j : ℕ) : visibleTube p n j = tube p (min n j) := by
  ext x
  change (∃ y : ℤ_[p], (p : ℤ_[p]) ^ j ∣ y ∧ PadicInt.toZModPow n y = PadicInt.toZModPow n x) ↔
    (p : ℤ_[p]) ^ (min n j) ∣ x
  constructor
  · rintro ⟨y, hy, hxy⟩
    obtain ⟨c, hc⟩ := (KummerClasses.translate_iff_same_residue n 1 y x).2 hxy
    rw [hc]
    apply dvd_add
    · exact (pow_dvd_pow _ (min_le_right n j)).trans hy
    · exact (pow_dvd_pow _ (min_le_left n j)).trans (by simp)
  · intro hx
    rcases le_total n j with h | h
    · rw [min_eq_left h] at hx
      obtain ⟨c, hc⟩ := hx
      refine ⟨0, dvd_zero _, (KummerClasses.translate_iff_same_residue n 1 0 x).1 ?_⟩
      exact ⟨c, by simpa using hc⟩
    · exact ⟨x, by simpa [min_eq_right h] using hx, rfl⟩

private theorem reduce_zero_of_mem {n : ℕ} {x : ℤ_[p]} (hx : x ∈ tube p n) :
    PadicInt.toZModPow n x = 0 := by
  change x ∈ RingHom.ker (PadicInt.toZModPow n)
  rwa [PadicInt.ker_toZModPow, Ideal.mem_span_singleton]

variable [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
variable (μ : Measure ℤ_[p]) [IsProbabilityMeasure μ] [Measure.IsAddLeftInvariant μ]

theorem visibleTube_mass (n j : ℕ) :
    μ.real (visibleTube p n j) = 1 / (p : ℝ) ^ (min n j) := by
  rw [visibleTube_eq, Measure.real, tube, DyadicCylinder.measure_pow_dvd μ]
  simp

private theorem tube_measurable (j : ℕ) : MeasurableSet (tube p j) := by
  have hset : tube p j = {x : ℤ_[p] | ‖x‖ ≤ (p : ℝ) ^ (-(j : ℤ))} := by
    ext x
    exact Ideal.mem_span_singleton.symm.trans (PadicInt.norm_le_pow_iff_mem_span_pow x j).symm
  rw [hset]
  exact (isClosed_le continuous_norm continuous_const).measurableSet

/-- The Haar fraction inside each visible residue cell. When n ≥ j, every
visible cell lies in the tube. When n < j, only the zero cell is visible
and p⁻⁽ʲ⁻ⁿ⁾ of its lifts lie in the tube. -/
noncomputable def averagedTube (p : ℕ) [Fact p.Prime] (n j : ℕ) : ℤ_[p] → ℝ :=
  (visibleTube p n j).indicator (fun _ ↦ 1 / (p : ℝ) ^ (j - min n j))

/-- Integrating the fractional coefficient retains the Haar mass at every depth. -/
theorem integral_averagedTube (n j : ℕ) :
    (∫ x, averagedTube p n j x ∂μ) = 1 / (p : ℝ) ^ j := by
  have hs : MeasurableSet (visibleTube p n j) := by
    rw [visibleTube_eq]
    exact tube_measurable _
  rw [averagedTube, integral_indicator_const _ hs, smul_eq_mul, visibleTube_mass]
  rw [one_div_mul_one_div, ← pow_add, Nat.add_sub_of_le (min_le_right n j)]

/-- The fractional coefficient preserves the tube integral against every
function of the observed residue. This characterizes averaging inside each
cell of the finite observation partition. -/
theorem averagedTube_pairing (n j : ℕ) (f : ZMod (p ^ n) → ℝ) :
    (∫ x, f (PadicInt.toZModPow n x) * averagedTube p n j x ∂μ) =
      ∫ x, f (PadicInt.toZModPow n x) * (tube p j).indicator 1 x ∂μ := by
  rcases le_total j n with hj | hn
  · simp [averagedTube, visibleTube_eq, min_eq_right hj, Pi.one_def]
  · have support (x : ℤ_[p]) (hx : x ∉ tube p n) :
        averagedTube p n j x = 0 ∧ (tube p j).indicator (1 : ℤ_[p] → ℝ) x = 0 := by
      have hy : x ∉ tube p j := fun h ↦ hx ((pow_dvd_pow _ hn).trans h)
      simp [averagedTube, visibleTube_eq, min_eq_left hn, hx, hy]
    have replace (u : ℤ_[p] → ℝ) (hu : ∀ x ∉ tube p n, u x = 0) :
        (fun x ↦ f (PadicInt.toZModPow n x) * u x) = fun x ↦ f 0 * u x := by
      funext x
      by_cases h : x ∈ tube p n
      · rw [reduce_zero_of_mem h]
      · simp [hu x h]
    rw [replace _ (fun x hx ↦ (support x hx).1), replace _ (fun x hx ↦ (support x hx).2),
      integral_const_mul, integral_const_mul, integral_averagedTube,
      integral_indicator_one (tube_measurable j), Measure.real, tube, DyadicCylinder.measure_pow_dvd μ]
    simp

/-- At any root depth and localization depth, Haar averaging gives the true
relative mass of the inverse displacement tube. -/
theorem averagedRatio (n N m : ℕ) :
    (∫ x, averagedTube p n (N + m) x ∂μ) / (∫ x, averagedTube p n N x ∂μ) =
      1 / (p : ℝ) ^ m := by
  rw [integral_averagedTube, integral_averagedTube, pow_add]
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero
  field_simp

/-- Relative visible mass of the depth-N inverse-return tube. The forward
displacement has the same visible tube as the reference, corresponding to m=0. -/
noncomputable def visibleRatio (n N m : ℕ) : ℝ :=
  μ.real (visibleTube p n (N + m)) / μ.real (visibleTube p n N)

/-- The ratio is determined by the number of extra digits actually observed. -/
theorem visibleRatio_eq (n N m : ℕ) :
    visibleRatio μ n N m = 1 / (p : ℝ) ^ (min n (N + m) - min n N) := by
  rw [visibleRatio, visibleTube_mass, visibleTube_mass]
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero
  have hle : min n N ≤ min n (N + m) := min_le_min_left n (Nat.le_add_right _ _)
  have hpow : (p : ℝ) ^ (min n (N + m)) =
      (p : ℝ) ^ (min n N) * (p : ℝ) ^ (min n (N + m) - min n N) := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  rw [hpow]
  field_simp

/-- An observation cutoff N+d resolves precisely min(d,m) extra digits. -/
theorem visibleRatio_diagonal (N d m : ℕ) :
    visibleRatio μ (N + d) N m = 1 / (p : ℝ) ^ (min d m) := by
  rw [visibleRatio_eq, Nat.add_min_add_left, min_eq_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left]

/-- At any fixed root level, sufficiently deep localization gives ratio one. -/
theorem fixed_root_depth_limit (n m : ℕ) :
    Tendsto (fun N : ℕ ↦ visibleRatio μ n N m) atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop n] with N hN
  rw [visibleRatio_eq, min_eq_left hN, min_eq_left (hN.trans (Nat.le_add_right N m))]
  simp

/-- Observing enough roots first gives the full displacement factor for every
fixed N. The value is independent of the subsequent localization depth. -/
theorem fixed_localization_limit (N m : ℕ) :
    Tendsto (fun n : ℕ ↦ visibleRatio μ n N m) atTop (𝓝 (1 / (p : ℝ) ^ m)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (N + m)] with n hn
  rw [visibleRatio_eq, min_eq_right hn, min_eq_right ((Nat.le_add_right N m).trans hn),
    Nat.add_sub_cancel_left]

/-- Positive inverse return depth has no unrestricted two-parameter limit:
different cofinal diagonals retain different amounts of phase information. -/
theorem no_joint_limit (m : ℕ) (hm : 0 < m) (c : ℝ) :
    ¬ Tendsto (fun i : ℕ × ℕ ↦ visibleRatio μ i.1 i.2 m) atTop (𝓝 c) := by
  intro h
  have along (d : ℕ) : c = 1 / (p : ℝ) ^ (min d m) := by
    have hpath : Tendsto (fun N : ℕ ↦ (N + d, N)) atTop atTop := by
      rw [← prod_atTop_atTop_eq]
      exact (tendsto_add_atTop_nat d).prodMk tendsto_id
    apply tendsto_nhds_unique_of_eventuallyEq (h.comp hpath) tendsto_const_nhds
    exact Eventually.of_forall fun N ↦ visibleRatio_diagonal μ N d m
  have hzero : c = 1 := by simpa using along 0
  have hfull : c = 1 / (p : ℝ) ^ m := by simpa using along m
  have hpow : 1 < (p : ℝ) ^ m :=
    one_lt_pow₀ (by exact_mod_cast (Fact.out : Nat.Prime p).one_lt) hm.ne'
  exact (inv_lt_one_of_one_lt₀ hpow).ne (by simpa [one_div] using hfull.symm.trans hzero)

end Curvy.RootTowerLimit
