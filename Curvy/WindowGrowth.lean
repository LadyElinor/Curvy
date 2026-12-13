module

public import Curvy.ReturnGrowth

/-! # Growth of the actual graded zeta traces

At a fixed cutoff the largest real part gives the exact exponential
rate. Opposite phases can hide it at isolated times, but cannot hide it
on arbitrarily late blocks as long as the number of distinct bases.
-/

@[expose] public section
namespace Curvy.Geometry
open Complex SpectralSupport Finset Filter
noncomputable section

/-- Different heights may give the same base under integer sampling. -/
def windowBases (N : ℕ) : Finset ℂ := (heightWindow N).image stepBase

def windowWeight (N : ℕ) : ℂ → ℂ :=
  grouped (heightWindow N) stepBase (fun p => (depth p.val : ℂ))

theorem window_moment (N : ℕ) :
    windowTrace N = moment (windowBases N) (windowWeight N) := by
  funext m
  rw [window_expansion]
  unfold moment windowWeight windowBases grouped
  symm
  calc
    _ = ∑ a ∈ (heightWindow N).image stepBase,
          ∑ p ∈ heightWindow N with stepBase p = a, (depth p.val : ℂ) * stepBase p ^ m := by
      apply sum_congr rfl
      intro a _
      rw [sum_mul]
      exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
    _ = _ := sum_fiberwise_of_maps_to (fun p hp => mem_image_of_mem stepBase hp) _

theorem window_rate_iff (N : ℕ) {R : ℝ} (hR : 0 < R) :
    RateAtMost (windowTrace N) R ↔
      ∀ p ∈ heightWindow N, Real.exp (p.val.re - 1/2) ≤ R := by
  rw [window_moment, moment_rate_iff hR]
  constructor
  · intro h p hp
    have he := h _ (mem_image_of_mem stepBase hp) (grouped_depth_ne_zero hp)
    simpa [stepBase, norm_exp] using he
  · intro h a ha _
    obtain ⟨p, hp, rfl⟩ := mem_image.mp ha
    simpa [stepBase, norm_exp] using h p hp

theorem window_limsup_iff (N : ℕ) {R : ℝ} (hR : 0 < R) :
    limsup (roots (windowTrace N)) atTop ≤ R ↔
      ∀ p ∈ heightWindow N, Real.exp (p.val.re - 1/2) ≤ R := by
  have hb : IsBoundedUnder (· ≤ ·) atTop (roots (windowTrace N)) := by
    rw [window_moment]
    exact moment_roots_bounded _ _
  rw [← rate_iff_limsup hR.le hb, window_rate_iff N hR]

/-- Exact rate, stated with an attaining point to avoid a maximum over
an empty window. The preceding inequality also handles empty windows. -/
theorem window_limsup_eq {N : ℕ} (hne : (heightWindow N).Nonempty) :
    ∃ p ∈ heightWindow N, (∀ q ∈ heightWindow N, q.val.re ≤ p.val.re) ∧
      limsup (roots (windowTrace N)) atTop = Real.exp (p.val.re - 1/2) := by
  obtain ⟨p,hp,hmax⟩ := (heightWindow N).exists_max_image (fun q => q.val.re) hne
  refine ⟨p, hp, hmax, le_antisymm ((window_limsup_iff N (Real.exp_pos _)).mpr
    (fun q hq => Real.exp_le_exp.mpr (sub_le_sub_right (hmax q hq) _))) ?_⟩
  by_contra! h
  obtain ⟨r, hr, hlt⟩ := exists_between (max_lt h (Real.exp_pos _))
  exact hlt.not_ge ((window_limsup_iff N (lt_of_le_of_lt (le_max_right _ _) hr)).mp
    (lt_of_le_of_lt (le_max_left _ _) hr).le p hp)

/-- A zero to the right forces large values in *every* sufficiently late
block for each strictly smaller positive test rate. -/
theorem window_spikes {N : ℕ} {p : Point} (hp : p ∈ heightWindow N)
    {r : ℝ} (hr : 0 < r) (h : r < Real.exp (p.val.re - 1/2)) :
    ∀ᶠ n : ℕ in atTop, ∃ m, n ≤ m ∧ m < n + (windowBases N).card ∧
      r ^ m < ‖windowTrace N m‖ := by
  rw [window_moment]
  have h' : r < ‖stepBase p‖ := by simpa [stepBase, norm_exp] using h
  simpa only [one_mul] using spike_in_every_late_block (s := windowBases N)
    (c := windowWeight N) (mem_image_of_mem stepBase hp) (grouped_depth_ne_zero hp)
    hr h' zero_le_one

/-- Only arbitrarily late stretches of control are required for each
rate. Their starting times can depend on both N and r. -/
theorem rh_iff_sparse_blocks :
    RiemannHypothesis ↔ ∀ N : ℕ, ∀ r : ℝ, 1 < r →
      ∃ᶠ n : ℕ in atTop, ∀ m, n ≤ m → m < n + (windowBases N).card →
        ‖windowTrace N m‖ ≤ r ^ m := by
  constructor
  · intro h N r hr
    obtain ⟨C, _, hb⟩ := rh_iff_bounded_window_traces.mp h N
    obtain ⟨M, hM⟩ := eventually_atTop.mp
      ((tendsto_pow_atTop_atTop_of_one_lt hr).eventually (eventually_ge_atTop C))
    apply Eventually.frequently
    filter_upwards [eventually_ge_atTop M, eventually_gt_atTop 0] with n hn hn' m lo _
    exact (hb m (hn'.trans_le lo)).trans (hM m (hn.trans lo))
  · intro h
    have bound (p : Point) : p.val.re ≤ 1/2 := by
      obtain ⟨N, hp⟩ := in_some_window p
      by_contra! hright
      obtain ⟨r, hr, hlt⟩ := exists_between (Real.one_lt_exp_iff.mpr (sub_pos.mpr hright))
      obtain ⟨_, good, m, lo, hi, bad⟩ :=
        ((h N r hr).and_eventually (window_spikes hp (zero_lt_one.trans hr) hlt)).exists
      exact bad.not_ge (good m lo hi)
    let D : Descent.Levels := fun _ => 0
    apply (Descent.rh_iff_spectrum D).mpr
    intro z
    let p := Descent.spectrumEquiv D z
    have hf : (1 - p.val).re ≤ 1/2 := bound (Geometry.flip p)
    rw [sub_re, one_re] at hf
    change p.val.re = 1/2
    linarith [bound p]

theorem rh_iff_subexponential :
    RiemannHypothesis ↔ ∀ N, RateAtMost (windowTrace N) 1 := by
  constructor
  · intro h N
    obtain ⟨C, _, hb⟩ := rh_iff_bounded_window_traces.mp h N
    apply rate_of_bound (C := C) zero_lt_one
    filter_upwards [eventually_gt_atTop 0] with m hm
    simpa using hb m hm
  · intro h
    apply rh_iff_sparse_blocks.mpr
    intro N r hr
    obtain ⟨M, hM⟩ := eventually_atTop.mp (h N r hr)
    exact ((eventually_ge_atTop M).mono (fun _ hn m lo _ => hM m (hn.trans lo))).frequently

theorem rh_iff_root_limsup :
    RiemannHypothesis ↔ ∀ N, limsup (roots (windowTrace N)) atTop ≤ 1 := by
  rw [rh_iff_subexponential]
  apply forall_congr'
  intro N
  rw [window_rate_iff N zero_lt_one, window_limsup_iff N zero_lt_one]

end
end Curvy.Geometry
