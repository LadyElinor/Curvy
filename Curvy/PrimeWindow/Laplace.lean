module

public import Curvy.PrimeWindow.Growth

/-! # Laplace transform of the actual arithmetic remainder

We integrate the summands on their exact support, justify the sum under
the integral, then subtract the two main terms. The only Dirichlet series
identity used here is for Re s > 5.
-/

@[expose] public section
namespace Curvy.PrimeWindow
open ArithmeticFunction Complex Set Filter Topology MeasureTheory
noncomputable section

variable {s : ℂ}

private theorem pulse_integral (hs : 5 < s.re) (n : ℕ) :
    (∫ t in Ioi (0:ℝ), (pulse n t : ℂ) * exp (-(s*t))) =
    LSeries.term (fun a => (vonMangoldt a:ℂ)) s n / (s*(s-1)) := by
  by_cases hn : 2 ≤ n
  swap
  · interval_cases n <;> simp [pulse,LSeries.term_def]
  have h : 1 ≤ (n:ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn0 : n ≠ 0 := by omega
  have hn' : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  have h₀ : (-s).re < 0 := by rw [neg_re]; linarith
  have h₁ : (1-s).re < 0 := by rw [sub_re,one_re]; linarith
  have hs0 : s ≠ 0 := fun e => by norm_num [e] at hs
  have hs1 : s ≠ 1 := fun e => by norm_num [e] at hs
  have hsub := sub_ne_zero.mpr hs1
  have he : (fun t : ℝ => (pulse n t : ℂ) * exp (-(s*t))) =
      (Ioi (Real.log n)).indicator (fun t : ℝ =>
        (vonMangoldt n:ℂ) * (exp ((1-s)*t) / n - exp (-s*t))) := by
    funext t
    by_cases ht : Real.log n < t
    · rw [indicator_of_mem (mem_Ioi.mpr ht),pulse,ite_eq_left ⟨hn,ht⟩,
        ofReal_mul,ofReal_sub,ofReal_div,ofReal_exp,ofReal_natCast,ofReal_one,
        sub_mul,one_mul,exp_sub,neg_mul,exp_neg]
      ring
    · simp [pulse,ht]
  have he₁ : exp ((1-s)*(Real.log n:ℂ)) = n/((n:ℂ)^s) := by
    rw [sub_mul,one_mul,exp_sub,← ofReal_exp,Real.exp_log (by positivity),
      ofReal_natCast,ofReal_log (by positivity),ofReal_natCast,
      Complex.cpow_def_of_ne_zero hn',mul_comm s]
  have he₀ : exp (-s*(Real.log n:ℂ)) = ((n:ℂ)^s)⁻¹ := by
    rw [neg_mul,exp_neg,ofReal_log (by positivity),ofReal_natCast,
      Complex.cpow_def_of_ne_zero hn',mul_comm s]
  rw [he,setIntegral_indicator measurableSet_Ioi,
    inter_eq_right.mpr (Ioi_subset_Ioi (Real.log_nonneg h)),integral_const_mul,
    integral_sub ((integrableOn_exp_mul_complex_Ioi h₁ _).div_const _)
      (integrableOn_exp_mul_complex_Ioi h₀ _),integral_div,
    integral_exp_mul_complex_Ioi h₁, integral_exp_mul_complex_Ioi h₀, he₁,he₀,
    LSeries.term_def,ite_eq_right hn0,show 1-s = -(s-1) by ring]
  have hc : (n:ℂ)^s ≠ 0 := by rw [Complex.cpow_def_of_ne_zero hn']; exact exp_ne_zero _
  field_simp
  ring

private theorem weighted_laplace (hs : 5 < s.re) :
    laplace (fun t => weighted (Real.exp t)) s = -logDeriv riemannZeta s / (s*(s-1)) := by
  let f (n : ℕ) (t : ℝ) := (pulse n t : ℂ) * exp (-(s*t))
  let b (n : ℕ) (t : ℝ) := pulse n t * Real.exp (-s.re*t)
  let g (t : ℝ) := weighted (Real.exp t)
  have hb (t : ℝ) : HasSum (fun n => b n t) (g t * Real.exp (-s.re*t)) :=
    (pulse_sum t).mul_right _
  have hm : IntegrableOn (fun t => ∑' n, b n t) (Ioi 0) := by
    have hi := moment_int weighted_growth (s := s) (z := 0) 0
      (by simpa using sub_pos.mpr hs)
    apply hi.norm.congr
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0:ℝ)))] with t ht
    have hp : 0 ≤ g t := by
      unfold g
      rw [← (pulse_sum t).tsum_eq]
      exact tsum_nonneg (fun n => pulse_nonneg n t)
    rw [(hb t).tsum_eq,moment_norm _ _ _ _ (le_of_lt ht),pow_zero,mul_one,
      zero_re,zero_sub,abs_of_nonneg hp]
  have hf (n : ℕ) : Measurable (f n) := by
    have := pulse_meas n
    unfold f
    fun_prop
  have hh : HasSum (fun n => ∫ t in Ioi (0:ℝ), f n t) (laplace g s) := by
    apply hasSum_integral_of_dominated_convergence b
      (fun n => (hf n).aestronglyMeasurable) _
      (Eventually.of_forall (fun t => (hb t).summable)) hm
    · exact Eventually.of_forall (fun t =>
        (Complex.hasSum_ofReal.mpr (pulse_sum t)).mul_right _)
    · intro n
      filter_upwards with t
      simp [f,b,norm_exp,abs_of_nonneg (pulse_nonneg n t)]
  have h1 : 1 < s.re := by linarith
  have hl := (LSeriesSummable_vonMangoldt h1).hasSum.div_const (s*(s-1))
  have hsum : HasSum (fun n => LSeries.term (fun a => (vonMangoldt a:ℂ)) s n /
      (s*(s-1))) (laplace g s) := by simpa only [f,pulse_integral hs] using hh
  rw [hsum.unique hl, ← LSeries, LSeries_vonMangoldt_eq_deriv_riemannZeta_div h1,
    logDeriv_apply,neg_div]

private theorem exp_growth : Growth Real.exp := by
  refine ⟨by fun_prop,fun t ht => ?_⟩
  rw [abs_of_pos (Real.exp_pos _)]
  linarith [Real.exp_le_exp.mpr (by linarith : t ≤ 3*t),Real.exp_pos (3*t)]

private theorem zeroth {z : ℂ} (hz : z.re < s.re-5) :
    (∫ t in Ioi (0:ℝ), moment Real.exp s 0 z t) = 1/(s-1-z) := by
  have he : moment Real.exp s 0 z = (fun t : ℝ => exp ((1+z-s)*t)) := by
    funext t
    rw [moment,pow_zero,mul_one,ofReal_exp,← exp_add]
    congr 1
    ring
  have h : (1+z-s).re < 0 := by simp only [sub_re,add_re,one_re]; linarith
  rw [he, integral_exp_mul_complex_Ioi h,ofReal_zero,mul_zero,exp_zero,
    show 1+z-s = -(s-1-z) by ring,neg_div_neg_eq]

private theorem first (hs : 5 < s.re) :
    (∫ t in Ioi (0:ℝ), moment Real.exp s 1 0 t) = 1/(s-1)^2 := by
  have h : (0:ℂ).re < s.re-5 := by simpa using sub_pos.mpr hs
  have hd := moment_deriv exp_growth 0 h
  have hn : s-1-(0:ℂ) ≠ 0 := by
    rw [sub_zero]
    exact sub_ne_zero.mpr (fun e => by norm_num [e] at hs)
  have hh := (hasDerivAt_const (0:ℂ) (1:ℂ)).div ((hasDerivAt_id' (0:ℂ)).const_sub (s-1)) hn
  have he : (fun z => ∫ t in Ioi (0:ℝ), moment Real.exp s 0 z t) =ᶠ[𝓝 (0:ℂ)]
      (fun z => 1/(s-1-z)) := by
    filter_upwards [(isOpen_lt continuous_re continuous_const).mem_nhds h] with z hz
    exact zeroth hz
  simpa using hd.unique (hh.congr_of_eventuallyEq he)

theorem laplace_eq (s : ℂ) (hs : 5 < s.re) :
    laplace (fun t => remainder (Real.exp t)) s = transform s := by
  have h : (0:ℂ).re < s.re-5 := by simpa using sub_pos.mpr hs
  let g (t : ℝ) := weighted (Real.exp t)
  let C := (1 + (Real.eulerMascheroniConstant:ℂ))
  have he : (fun t : ℝ => (remainder (Real.exp t) : ℂ)*exp (-(s*t))) =
      fun t : ℝ => moment g s 0 0 t - moment Real.exp s 1 0 t +
        C * moment Real.exp s 0 0 t := by
    funext t
    simp only [remainder,Real.log_exp,ofReal_add,ofReal_sub,ofReal_mul,ofReal_one,
      moment,pow_zero,pow_one,zero_sub,neg_mul,C,g]
    ring
  have hg : (∫ t in Ioi (0:ℝ), moment g s 0 0 t) = laplace g s := by
    simp [moment,laplace,neg_mul]
  have h0 : s ≠ 0 := fun e => by norm_num [e] at hs
  have h1 : s ≠ 1 := fun e => by norm_num [e] at hs
  have hw : IntegrableOn (moment g s 0 0) (Ioi 0) := moment_int weighted_growth 0 h
  have ht := moment_int exp_growth 1 h
  rw [laplace,he,integral_add (f := fun t => moment g s 0 0 t - moment Real.exp s 1 0 t) (hw.sub ht) ((moment_int exp_growth 0 h).const_mul C),
    integral_sub hw ht,integral_const_mul,hg,first hs,zeroth h,sub_zero]
  unfold g
  rw [weighted_laplace hs,transform_eq h0 h1 (riemannZeta_ne_zero_of_one_le_re (by linarith))]
  unfold C
  ring

theorem zeta_transform : Transform (fun t => remainder (Real.exp t)) transform :=
  ⟨laplace_eq,transform_regular,transform_pole⟩

end
end Curvy.PrimeWindow
