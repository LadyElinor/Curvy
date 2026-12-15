module

public import Curvy.DensityComparison
public import Curvy.ZeroMultiplicity

/-! # From an off-ordinate estimate to both terms of the zero density

The right-limit step only needs estimates at heights away from zeros.
Curvy.RiemannVonMangoldt supplies them unconditionally.
-/

@[expose] public section

namespace Curvy

open Filter Asymptotics
open scoped Topology

/-- The smooth term in the Riemann–von Mangoldt formula for positive zero heights. -/
noncomputable def smoothCount (T : ℝ) : ℝ :=
  T / (2 * Real.pi) * (Real.log (T / (2 * Real.pi)) - 1) + 7 / 8

/-- The two-term phase from the real gamma factor, without the Stirling remainder. -/
noncomputable def thetaMain (T : ℝ) : ℝ :=
  T / 2 * (Real.log (T / (2 * Real.pi)) - 1) - Real.pi / 8

theorem thetaMain_count (T : ℝ) : 1 + thetaMain T / Real.pi = smoothCount T := by
  unfold thetaMain smoothCount
  field_simp
  ring

def offOrdinate (T : ℝ) : Prop :=
  ∀ z ∈ zerosInStripUpTo riemannZeta T, z.im ≠ T

/-- Immediately to the right of every height the inclusive count is constant,
and no point of this short open interval is itself a zero height. -/
theorem zeroCount_right (T : ℝ) :
    ∀ᶠ t in 𝓝[>] T, zetaZeroCount t = zetaZeroCount T ∧ offOrdinate t := by
  have gap : ∀ᶠ t in 𝓝 T, ∀ z ∈ zerosInStripUpTo riemannZeta (T+1), T < z.im → t < z.im := by
    rw [(zetaZerosInStripUpTo_finite _).eventually_all]
    intro z _
    by_cases hz : T < z.im
    · exact (eventually_lt_nhds hz).mono (fun _ ht _ => ht)
    · exact Eventually.of_forall (fun _ h => (hz h).elim)
  rw [eventually_nhdsWithin_iff]
  filter_upwards [gap, eventually_lt_nhds (show T < T + 1 by linarith)] with t hgap ht htt
  change T < t at htt
  have down : zerosInStripUpTo riemannZeta t ⊆ zerosInStripUpTo riemannZeta T := by
    rintro z ⟨hz, ha, hb, hp, hu⟩
    exact ⟨hz, ha, hb, hp, le_of_not_gt (fun h => (not_lt_of_ge hu)
      (hgap z ⟨hz, ha, hb, hp, hu.trans ht.le⟩ h))⟩
  have heq : (zetaZerosInStripUpTo_finite t).toFinset =
      (zetaZerosInStripUpTo_finite T).toFinset := by
    ext z
    rw [Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
    exact ⟨fun h => down h, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.trans htt.le⟩⟩
  exact ⟨by rw [zetaZeroCount, zetaZeroCount, heq],
    fun _ hz => ((down hz).2.2.2.2.trans_lt htt).ne⟩

/-- The analytic input is only required at heights that miss all strip zeros. -/
def offOrdinateBound : Prop := ∃ C : ℝ, ∀ᶠ T in atTop, offOrdinate T →
    |(zetaZeroCount T : ℝ) - smoothCount T| ≤ C * Real.log T

/-- Transfer a bound on a right neighborhood at the same constant. -/
theorem inclusive_at {T C : ℝ} (hp : 0 < T)
    (h : ∀ t : ℝ, T < t → offOrdinate t →
      |(zetaZeroCount t : ℝ) - smoothCount t| ≤ C * Real.log t) :
    |(zetaZeroCount T : ℝ) - smoothCount T| ≤ C * Real.log T := by
  have hlog : ContinuousAt (fun t : ℝ => Real.log (t / (2*Real.pi))) T :=
    (continuousAt_id.div_const _).log (div_pos hp (by positivity)).ne'
  have hs : ContinuousAt smoothCount T :=
    ((continuousAt_id.div_const _).mul (hlog.sub continuousAt_const)).add continuousAt_const
  apply le_of_tendsto_of_tendsto (b := 𝓝[>] T)
    ((tendsto_const_nhds (x := (zetaZeroCount T : ℝ))).sub hs.continuousWithinAt.tendsto).abs
    ((Real.continuousAt_log hp.ne').continuousWithinAt.tendsto.const_mul C)
  filter_upwards [zeroCount_right T, self_mem_nhdsWithin] with t ht hgt
  rw [← ht.1]
  exact h t hgt ht.2

theorem inclusive_error (h : offOrdinateBound) :
    (fun T => (zetaZeroCount T : ℝ) - smoothCount T) =O[atTop] Real.log := by
  obtain ⟨C, hc⟩ := h
  obtain ⟨A, ha⟩ := eventually_atTop.1 hc
  refine isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop A, eventually_gt_atTop (1 : ℝ)] with T hA hT
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.log_pos hT)]
  exact inclusive_at (zero_lt_one.trans hT) fun t ht => ha t (hA.trans ht.le)

noncomputable def linearCoefficient : ℝ := -(Real.log (2 * Real.pi) + 1) / (2 * Real.pi)

/-- The smooth count already determines the next coefficient. -/
theorem smooth_linear_limit :
    Tendsto (fun T => (smoothCount T - T * Real.log T / (2 * Real.pi)) / T)
      atTop (𝓝 linearCoefficient) := by
  have h := (tendsto_const_nhds (x := linearCoefficient)).add
    ((tendsto_const_nhds (x := (7/8 : ℝ))).div_atTop (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop))
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T ht
  simp only [id_eq]
  unfold linearCoefficient smoothCount
  rw [Real.log_div ht.ne' (by positivity)]
  field_simp
  ring

theorem counting_limits (h : offOrdinateBound) :
    Tendsto (fun T => ((zetaZeroCount T : ℝ) - T * Real.log T / (2 * Real.pi)) / T)
      atTop (𝓝 linearCoefficient) ∧
    Tendsto (fun T => (zetaZeroCount T : ℝ) / (T * Real.log T))
      atTop (𝓝 (1 / (2 * Real.pi))) := by
  have he := ((inclusive_error h).trans_isLittleO Real.isLittleO_log_id_atTop).tendsto_div_nhds_zero
  have hl := he.add smooth_linear_limit
  rw [zero_add] at hl
  have hl' : Tendsto (fun T => ((zetaZeroCount T : ℝ) - T * Real.log T / (2 * Real.pi)) / T)
      atTop (𝓝 linearCoefficient) := by
    refine hl.congr ?_
    intro t
    dsimp
    ring
  refine ⟨hl', ?_⟩
  have hq := (hl'.div_atTop Real.tendsto_log_atTop).add (tendsto_const_nhds (x := 1 / (2 * Real.pi)))
  rw [zero_add] at hq
  refine hq.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
  have hp := Real.log_pos ht
  have ht' := zero_lt_one.trans ht
  field_simp
  ring

theorem linear_below_actual_count {M : ℝ → ℝ} (hM : M =O[atTop] (fun T : ℝ => T))
    (h : offOrdinateBound) : ∀ᶠ T in atTop, |M T| < (zetaZeroCount T : ℝ) :=
  linear_count_lt_of_riemann_von_mangoldt hM (counting_limits h).2

end Curvy
