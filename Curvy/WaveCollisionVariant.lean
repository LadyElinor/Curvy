module

public import Curvy.WaveComparison
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! An additional reversible six-direction collision and finite spectral
identities. The formal results below concern Boolean local permutations,
their half-filled independent-site Jacobian, and scalar inequalities used
in the acoustic cluster argument. They are not a hydrodynamic-limit theorem. -/
@[expose] public section
namespace Curvy.WaveCollisionVariant

open WaveGeometry WaveComparison

/-- Six further nonzero-momentum triple transpositions, disjoint from the
original FHP-inspired collision table. -/
def extraTriples (s : Fin 64) : Fin 64 :=
  match s.val with
  | 11 => 38 | 38 => 11
  | 13 => 22 | 22 => 13
  | 19 => 37 | 37 => 19
  | 25 => 52 | 52 => 25
  | 26 => 44 | 44 => 26
  | 41 => 50 | 50 => 41
  | _ => s

def extendedCollision (positive : Bool) (s : Fin 64) : Fin 64 :=
  extraTriples (hexCollision positive s)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem extended_conserves :
    ∀ (positive : Bool) (s : Fin 64),
      hexMass (extendedCollision positive s) = hexMass s ∧
      hexMomentumX (extendedCollision positive s) = hexMomentumX s ∧
      hexMomentumY (extendedCollision positive s) = hexMomentumY s := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem extended_inverse :
    ∀ (positive : Bool) (s : Fin 64),
      extendedCollision (!positive) (extendedCollision positive s) = s := by decide

def extendedNumerator (i j : Fin 6) : ℤ :=
  (List.range 64).foldl (fun acc a =>
    let s : Fin 64 := ⟨a % 64, Nat.mod_lt _ (by decide)⟩
    acc + (occupied (extendedCollision true s) i.val +
      occupied (extendedCollision false s) i.val) *
      (2*occupied s j.val-1)) 0

def extendedNumeratorMatrix : Matrix (Fin 6) (Fin 6) ℤ :=
  !![36,16,8,-20,8,16; 16,36,16,8,-20,8; 8,16,36,16,8,-20;
     -20,8,16,36,16,8; 8,-20,8,16,36,16; 16,8,-20,8,16,36]

def extendedJacobian : Matrix (Fin 6) (Fin 6) ℚ :=
  !![9/16,1/4,1/8,-5/16,1/8,1/4;
     1/4,9/16,1/4,1/8,-5/16,1/8;
     1/8,1/4,9/16,1/4,1/8,-5/16;
     -5/16,1/8,1/4,9/16,1/4,1/8;
     1/8,-5/16,1/8,1/4,9/16,1/4;
     1/4,1/8,-5/16,1/8,1/4,9/16]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem extended_numerator_table (i j : Fin 6) :
    extendedNumerator i j = extendedNumeratorMatrix i j := by
  fin_cases i <;> fin_cases j <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem extended_jacobian_table (i j : Fin 6) :
    (extendedNumerator i j : ℚ) / 64 = extendedJacobian i j := by
  rw [extended_numerator_table]
  fin_cases i <;> fin_cases j <;> norm_num [extendedNumeratorMatrix,extendedJacobian]

/-- Quadrupole (angular modes 2 and 4) and alternating (mode 3) projectors. -/
def quadrupole : Matrix (Fin 6) (Fin 6) ℚ :=
  !![1/3,-1/6,-1/6,1/3,-1/6,-1/6;
     -1/6,1/3,-1/6,-1/6,1/3,-1/6;
     -1/6,-1/6,1/3,-1/6,-1/6,1/3;
     1/3,-1/6,-1/6,1/3,-1/6,-1/6;
     -1/6,1/3,-1/6,-1/6,1/3,-1/6;
     -1/6,-1/6,1/3,-1/6,-1/6,1/3]

def alternating : Matrix (Fin 6) (Fin 6) ℚ :=
  !![1/6,-1/6,1/6,-1/6,1/6,-1/6;
     -1/6,1/6,-1/6,1/6,-1/6,1/6;
     1/6,-1/6,1/6,-1/6,1/6,-1/6;
     -1/6,1/6,-1/6,1/6,-1/6,1/6;
     1/6,-1/6,1/6,-1/6,1/6,-1/6;
     -1/6,1/6,-1/6,1/6,-1/6,1/6]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem sector_sum : triangleProjection + quadrupole + alternating = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [triangleProjection,quadrupole,alternating,Matrix.add_apply,Matrix.one_apply]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem extended_decomposition :
    extendedJacobian = triangleProjection + (-1/8 : ℚ) • quadrupole +
      (5/8 : ℚ) • alternating := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [extendedJacobian,triangleProjection,quadrupole,alternating,
      Matrix.add_apply,Matrix.smul_apply]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem extended_conserved_sector : triangleProjection * extendedJacobian = triangleProjection := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [extendedJacobian,triangleProjection,Matrix.mul_apply,Fin.sum_univ_succ]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem extended_quadrupole_sector : quadrupole * extendedJacobian = (-1/8 : ℚ) • quadrupole := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [extendedJacobian,quadrupole,Matrix.mul_apply,Matrix.smul_apply,Fin.sum_univ_succ]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem extended_alternating_sector : alternating * extendedJacobian = (5/8 : ℚ) • alternating := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [extendedJacobian,alternating,Matrix.mul_apply,Matrix.smul_apply,Fin.sum_univ_succ]

theorem extended_trace : extendedJacobian.trace = 27/8 := by
  norm_num [extendedJacobian,Matrix.trace,Matrix.diag,Fin.sum_univ_succ]

/-- Scalar part of the cluster radius estimate for 0 ≤ k ≤ (1-r)/8.
The operator-norm and Schur-complement argument is in the accompanying note. -/
theorem cluster_radius_bound (r k : ℝ) (hr : 0 ≤ r) (hr1 : r < 1)
    (hk : 0 ≤ k) (hsmall : k ≤ (1-r)/8) :
    k/2 + r*k/(1-r-2*k) ≤ 1/4 := by
  have hd : 0 < 1-r-2*k := by linarith
  have hratio : k / (1-r-2*k) ≤ 1/4 := by
    apply (div_le_iff₀ hd).2
    linarith
  have hmul := mul_le_mul_of_nonneg_left hratio hr
  rw [← mul_div_assoc] at hmul
  linarith

/-- Fourth-moment variance controls the leading sound attenuation.
Scaled coordinates: q=(x,y) with unit physical direction when 3x²+y²=3/4.
This is the radial variance identity, not the analytic spectral expansion. -/
theorem triangle_scaled_variance (x y : ℝ) :
    ((2*x)^4+(x+y)^4+(-x+y)^4+(-2*x)^4+(-x-y)^4+(x-y)^4)/6 -
      (((2*x)^2+(x+y)^2+(-x+y)^2+(-2*x)^2+(-x-y)^2+(x-y)^2)/6)^2 =
      (2/9)*(3*x^2+y^2)^2 := by
  rw [triangle_fourth,triangle_second]
  ring

theorem square_variance (x y : ℝ) :
    (x^4+y^4+(-x)^4+(-y)^4)/4 -
      ((x^2+y^2+(-x)^2+(-y)^2)/4)^2 = (x^2-y^2)^2/4 := by ring

/-- At unit physical direction the triangular variance is 1/8.
Leading coefficients for projection, original and extended collision. -/
theorem attenuation_constants :
    ((1+(0 : ℚ))/(2*(1-0)))*(1/8) = 1/16 ∧
    ((1+(5/8 : ℚ))/(2*(1-5/8)))*(1/8) = 13/48 ∧
    ((1+(-1/8 : ℚ))/(2*(1-(-1/8))))*(1/8) = 7/144 := by norm_num

end Curvy.WaveCollisionVariant
