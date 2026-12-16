module

public import Curvy.PrimeOrders.Branches
public import Curvy.PrimeOrders.Increments

/-! # From the local points of X to a mean of isolated tests

For the two groups of unit marks the input to the integral is read
directly from the p-adic displacement of the cube. The first-order
bound d = c-1 is specified as part of the test. Interpreting it as a
bound on a lift remains a distinct issue.
-/

@[expose] public section
noncomputable section
namespace Curvy.PrimeOrders.LocalX
open Polynomial Finset Isolated ThreeSites
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {i b r u : PadicAlgCl p} {m : ℕ}

def distance (p m : ℕ) := ((p:ℝ)^m)⁻¹

omit [Fact p.Prime] in
theorem dist_bounds (hp : 5 ≤ p) (hm : 0 < m) :
    0 < distance p m ∧ distance p m < 1 := by
  have hp' : (1:ℝ) < p := by exact_mod_cast (by omega : 1 < p)
  exact ⟨inv_pos.mpr (by positivity),inv_lt_one_of_one_lt₀ (one_lt_pow₀ hp' hm.ne')⟩

def order (p : ℕ) (δ : ℝ) := -Real.log δ / L p

omit [Fact p.Prime] in
theorem read_order (hp : 5 ≤ p) (m : ℕ) : order p (distance p m) = m := by
  have h := Real.log_pos (show (1:ℝ) < p by exact_mod_cast (by omega : 1 < p))
  rw [order,distance,L,Real.log_inv,neg_neg,Real.log_pow,mul_div_cancel_right₀ _ h.ne']

private theorem sum_points (hi : i^2 = -1) (hb : b ≠ 1) (hr : r ∈ nthRootsFinset 4 b)
    (f : PadicAlgCl p → ℝ) (a : ℝ) (h : ∀ u : PadicAlgCl p, u^3 = twist i r → f u = a) :
    ∑ u ∈ points i r, f u = 3*a := by
  rw [sum_congr (rfl : points i r = points i r) (g:=fun _ => a)
      (fun u hu => h u ((mem_nthRootsFinset (by decide) _).mp hu)),
    sum_const,three_points hi hb hr,nsmul_eq_mul]
  norm_num

/-- Sum any test constant on the four pieces. Two branches have
nonunit cube, one meets the short triangle and one the long triangle. -/
theorem quarters (hp : 5 ≤ p) (hi : i^2 = -1) (hm : 0 < m)
    (hb : ‖b-1‖ = distance p m)
    (f : PadicAlgCl p → ℝ) (a₀ a₁ a₂ a₃ : ℝ)
    (h₀ : ∀ u, ‖u^3‖ = (distance p m)⁻¹ → f u = a₀)
    (h₁ : ∀ u, ‖u^3‖ = distance p m → f u = a₁)
    (h₂ : ∀ u, ‖u^3+1‖ = distance p m → f u = a₂)
    (h₃ : ∀ u, ‖u^3-1‖ = distance p m → f u = a₃) :
    ∑ u ∈ fibre i b, f u = 3*a₀ + (3*a₁ + (3*a₂ + 3*a₃)) := by
  obtain ⟨hd,hl⟩ := dist_bounds hp hm
  have hb₁ : b ≠ 1 := sub_ne_zero.mp (norm_ne_zero_iff.mp (hb.trans_ne hd.ne'))
  obtain ⟨r,hr,hr'⟩ := lift_four hp (hb.trans_lt hl)
  have h := hr'.trans hb
  have hne := norm_ne_zero_iff.mp ((near_unit (h.trans_lt hl)).trans_ne one_ne_zero)
  obtain ⟨e,f'⟩ := outer hp hi (h.trans_lt hl)
  obtain ⟨g,j⟩ := inner hp hi (h.trans_lt hl)
  have hs := four_branches hi hr
  rw [fibre,sum_biUnion (disjoint hi hb₁),sum_four hi hr hne]
  exact congrArg₂ (·+·)
    (sum_points hi hb₁ (by rw [hs]; simp) f _ (fun u hu => h₀ u (by rw [hu,e,h])))
    (congrArg₂ (·+·)
      (sum_points hi hb₁ (by rw [hs]; simp) f _ (fun u hu => h₁ u (by rw [hu,f',h])))
      (congrArg₂ (·+·)
        (sum_points hi hb₁ (by rw [hs]; simp) f _ (fun u hu => h₂ u (by rw [hu,g,h])))
        (sum_points hi hb₁ (by rw [hs]; simp) f _ (fun u hu => h₃ u (by rw [hu,j,h])))))

private theorem away (hu : ‖u^3‖ ≠ 1) :
    ¬ ‖u^3-1‖ < 1 ∧ ¬ ‖u^3+1‖ < 1 := by
  refine ⟨fun h => hu (near_unit h),fun h => hu ?_⟩
  exact perturb (x:=-1) (by simp) (by simpa using h)

/-- The choices of branch and contact use the point alone. -/
def test (u : PadicAlgCl p) :=
  if ‖u^3-1‖ < 1 then
    let c := order p ‖u^3-1‖
    gain short c (c-1) (weight short c)
  else if ‖u^3+1‖ < 1 then
    let c := order p ‖u^3+1‖
    gain long c (c-1) (weight long c)
  else gain 0 0 0 0

theorem test_away (h : ‖u^3‖ ≠ 1) : test u = 0 := by
  rw [test,ite_eq_right (away h).1,ite_eq_right (away h).2,off _ le_rfl,zero_div]

/-- Direct extraction of each flag count as a sum of indicators. -/
theorem contacts (hp : 5 ≤ p) (hi : i^2 = -1) (hm : 0 < m)
    (hb : ‖b-1‖ = distance p m) :
    (fibre i b |>.filter (fun u => ‖u^3-1‖ < 1)).card = 3 ∧
    (fibre i b |>.filter (fun u => ‖u^3+1‖ < 1)).card = 3 := by
  obtain ⟨hd,hl⟩ := dist_bounds hp hm
  have ht := (one_lt_inv₀ hd).mpr hl
  have h₁ := quarters hp hi hm hb (fun u => if ‖u^3-1‖ < 1 then 1 else 0) 0 0 0 1
    (fun _ h => ite_eq_right (away (h.trans_ne ht.ne')).1)
    (fun _ h => ite_eq_right (away (h.trans_ne hl.ne)).1)
    (fun _ h => ite_eq_right (not_lt.mpr (excludes_other hp (h.trans_lt hl)).ge))
    (fun _ h => ite_eq_left (h.trans_lt hl))
  have h₂ := quarters hp hi hm hb (fun u => if ‖u^3+1‖ < 1 then 1 else 0) 0 0 1 0
    (fun _ h => ite_eq_right (away (h.trans_ne ht.ne')).2)
    (fun _ h => ite_eq_right (away (h.trans_ne hl.ne)).2)
    (fun _ h => ite_eq_left (h.trans_lt hl))
    (fun _ h => ite_eq_right fun h' => (h.trans_lt hl).ne (excludes_other hp h'))
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one] at h₁ h₂
  norm_num at h₁ h₂
  exact ⟨by exact_mod_cast h₁,by exact_mod_cast h₂⟩

/-- No averaged gain or prescribed mark count is an input to this identity. -/
theorem average (hp : 5 ≤ p) (hi : i^2 = -1) (hm : 3 ≤ m)
    (hb : ‖b-1‖ = distance p m) :
    (∑ u ∈ fibre i b, test u) / 12 = mean m := by
  have hm' : (3:ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨hd,hl⟩ := dist_bounds hp (show 0 < m by omega)
  have ht := (one_lt_inv₀ hd).mpr hl
  rw [quarters hp hi (by omega) hb test 0 0 (value long m) (value short m)
    (fun _ h => test_away (h.trans_ne ht.ne'))
    (fun _ h => test_away (h.trans_ne hl.ne)) ?_ ?_,mean]
  · ring
  · intro u h
    rw [test,ite_eq_right (not_lt.mpr (excludes_other hp (h.trans_lt hl)).ge),
      ite_eq_left (h.trans_lt hl)]
    dsimp only
    rw [h,read_order hp,(optimum hm' (Or.inr rfl)).1]
  · intro u h
    rw [test,ite_eq_left (h.trans_lt hl)]
    dsimp only
    rw [h,read_order hp,(optimum hm' (Or.inl rfl)).1]

end Curvy.PrimeOrders.LocalX
end
