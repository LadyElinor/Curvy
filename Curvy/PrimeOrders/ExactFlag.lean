module

public import Curvy.PrimeOrders.FlagBounds

/-! # When the logarithmic loss is exact

The unit factors in the chart have integral coefficients. They preserve
the leading nonintegral part of the logarithmic coefficient.
-/

@[expose] public section
noncomputable section
namespace Curvy.PrimeOrders.LocalX.Coefficients

open ThreeSites
variable {p : ℕ} [Fact p.Prime] {d : Coefficients p}
    {x y i j r u v ζ : PadicAlgCl p}

def Leading (d : Coefficients p) (x : PadicAlgCl p) := x ≠ 0 ∧ ‖d.L x‖ = (p:ℝ)

private theorem keep {x y : ℂ_[p]} (h : ‖x-y‖ ≤ 1) (hy : ‖y‖ = (p:ℝ)) :
    ‖x‖ = (p:ℝ) := by
  have hp : (1:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hl := h.trans_lt (hp.trans_eq hy.symm)
  exact (show ‖x‖ = ‖y‖ by
    have e := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hl.ne
    rwa [sub_add_cancel,max_eq_right hl.le] at e).trans hy

private theorem unit_error (hx : x ≠ 0) (a : d.Good 1 y) (hy : ‖y‖ = 1) :
    ‖d.L (x*y)-d.L x‖ ≤ 1 := by
  have h := d.product x y hx (nz hy)
  have e := (PadicComplex.isNonarchimedean p _ _).trans (max_le h (a.log hy))
  rwa [show d.L (x*y)-(d.L x+d.L y)+d.L y = d.L (x*y)-d.L x by ring] at e

theorem Leading.mul (h : d.Leading x) (a : d.Good 1 y) (hy : ‖y‖ = 1) :
    d.Leading (x*y) :=
  ⟨mul_ne_zero h.1 (nz hy),keep (unit_error h.1 a hy) h.2⟩

theorem Leading.div (h : d.Leading x) (a : d.Good 1 y) (hy : ‖y‖ = 1) :
    d.Leading (x/y) := by
  have hn := div_ne_zero h.1 (nz hy)
  have he := unit_error hn a hy
  rw [div_mul_cancel₀ _ (nz hy),norm_sub_rev] at he
  exact ⟨hn,keep he h.2⟩

theorem leading_integer (d : Coefficients p) {n : ℕ} (hn : n ≠ 0)
    (he : ¬ p ∣ n.factorization p) : d.Leading n := by
  have h : p.Prime := Fact.out
  have hp : (p:PadicAlgCl p) ≠ 0 := by exact_mod_cast h.ne_zero
  have hp' : ‖d.L p‖ = (p:ℝ) := by
    have hv := congrArg (‖·‖) d.prime
    rw [norm_mul,← PadicComplex.coe_natCast,PadicComplex.norm_extends,
        ← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)),PadicAlgCl.norm_extends,Padic.norm_p,
        norm_one,map_natCast,← div_eq_inv_mul] at hv
    exact (div_eq_iff (show (p:ℝ) ≠ 0 by exact_mod_cast h.ne_zero)).mp hv |>.trans (one_mul _)
  have hh : d.Leading ((p:PadicAlgCl p)^n.factorization p) := by
    refine ⟨pow_ne_zero _ hp,keep (d.power_error hp _) ?_⟩
    rw [norm_mul,← PadicComplex.coe_natCast,PadicComplex.norm_extends,unit_nat he,one_mul,hp']
  have e : (n:PadicAlgCl p) = (p:PadicAlgCl p)^n.factorization p * (ordCompl[p] n:ℕ) := by
    rw [← Nat.cast_pow,← Nat.cast_mul,Nat.ordProj_mul_ordCompl_eq_self]
  rw [e]
  exact hh.mul (d.nat _) (unit_nat (Nat.not_dvd_ordCompl h hn))

theorem leading_four (d : Coefficients p) (hp : 5 ≤ p) (t : Triple) (hc : p ∣ t.c)
    (he : ¬ p ∣ t.c.factorization p) (hr : r^4 = base t p) (ha : ‖r-1‖ < 1) :
    d.Good 1 r ∧ d.Leading (r-1) := by
  have a := (d.near_four hp t hc (one_le p) (d.integer t.hc.ne') hr ha).1
  have hb : ‖(t.b : PadicAlgCl p)‖ = 1 :=
    unit_nat fun h => (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,Fact.out,h,hc⟩) t.cop_bc
  have h := ((d.leading_integer t.hc.ne' he).mul ((d.unit le_rfl).neg hp le_rfl)
    (by simp)).div (d.nat _) hb
  rw [mul_neg_one,← base_sum,← hr] at h
  have hg : d.Good 1 ((r+1)*(r^2+1)) := by
    rw [sq]
    exact (a.add (d.unit le_rfl) le_rfl).mul
      ((a.mul a le_rfl).add (d.unit le_rfl) le_rfl) le_rfl
  have h₁ : ‖r+1‖ = 1 := perturb (unit_two hp) (by rwa [show r+1-2 = r-1 by ring])
  have h₂ : ‖r^2+1‖ = 1 := perturb (unit_two hp)
    (by rw [show r^2+1-2 = r^2-1 by ring,square hp ha];exact ha)
  have hu : ‖(r+1)*(r^2+1)‖ = 1 := by rw [norm_mul,h₁,h₂,mul_one]
  exact ⟨a,by
    rw [show r-1 = (r^4-1)/((r+1)*(r^2+1)) by rw [eq_div_iff (nz hu)];ring]
    exact h.div hg hu⟩

theorem leading_chart (d : Coefficients p) (hp : 5 ≤ p) (t : Triple) (hc : p ∣ t.c)
    (he : ¬ p ∣ t.c.factorization p) (hi : i^2 = -1) (hj : j^2 = -1)
    (hr : r^4 = base t p) (ha : ‖r-1‖ < 1) (hu : u ∈ points i (j*r))
    (hz : ζ^2+ζ+1 = 0) (gu : d.Good 1 u) (hv : v^3 = i*j)
    (hd : ‖u-v‖ = distance p (t.c.factorization p)) (gy : d.Good 1 y) (hy : ‖y‖ = 1) :
    d.Leading (det ζ v u/y) := by
  obtain ⟨a,h⟩ := d.leading_four hp t hc he hr ha
  have g := d.sign hp hj
  have hn : ‖i*(j-1)‖ = 1 := by
    rw [norm_mul,unit_i hi,one_mul,norm_sub_rev]
    simpa using (inner_units hp hj (r:=1) (by simp)).1
  have hs : d.Leading (u^3-v^3) := by
    rw [hv,(Polynomial.mem_nthRootsFinset (by decide : 0 < 3) _).mp hu,
        inner_difference hp i hj ha]
    exact (h.mul ((d.sign hp hi).mul (g.sub (d.unit le_rfl) hp le_rfl) le_rfl) hn).div
      ((d.unit le_rfl).sub (g.mul a le_rfl) hp le_rfl) (inner_units hp hj ha).1
  have h₀ : ‖u^3-v^3‖ = ‖u-v‖ := by
    rw [hv,inner_norm hp hi hj ha hu,← fourth hp ha,hr,displacement t hc,hd]
  have gv : d.Good 1 v := cube_root hp le_rfl
    (by rw [hv,norm_mul,unit_i hi,unit_i hj,one_mul])
    (by rw [hv];exact (d.sign hp hi).mul g le_rfl)
  have hc' : d.Good 1 (u^2+u*v+v^2) := by
    rw [sq,sq]
    exact ((gu.mul gu le_rfl).add (gu.mul gv le_rfl) le_rfl).add (gv.mul gv le_rfl) le_rfl
  have e : u^3-v^3 = (u-v)*(u^2+u*v+v^2) := by ring
  have hn' : ‖u-v‖ ≠ 0 := h₀.symm.trans_ne (norm_ne_zero_iff.mpr hs.1)
  rw [e,norm_mul] at h₀
  have h₁ : ‖u^2+u*v+v^2‖ = 1 := mul_left_cancel₀ hn' (h₀.trans (mul_one _).symm)
  have h₂ := hs.div hc' h₁
  rw [e,mul_div_cancel_right₀ _ (nz h₁)] at h₂
  rw [show det ζ v u = (u-v)*(ζ-ζ^2) by unfold det;ring]
  exact (h₂.mul (d.rho hp hz).2 (unit_rho hp hz)).div gy hy

end Curvy.PrimeOrders.LocalX.Coefficients
end
