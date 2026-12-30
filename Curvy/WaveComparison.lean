module

public import Curvy.WaveGeometry
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel

/-! Matched lattice comparison: finite identities only. The mean-field Jacobian
is differentiated under independent Bernoulli occupancy, not a theorem about
the correlated Boolean evolution or a continuum limit. -/
@[expose] public section
namespace Curvy.WaveComparison

open WaveGeometry

/-- The sixth moment exhibits the first nonradial triangular stencil term. -/
theorem triangle_sixth (x y : ℝ) :
    (2*x)^6+(x+y)^6+(-x+y)^6+(-2*x)^6+(-x-y)^6+(x-y)^6 =
      132*x^6+60*x^4*y^2+60*x^2*y^4+4*y^6 := by ring

theorem triangle_physical_sixth_anisotropy :
    (2 : ℝ) + 4*(1/2)^6 ≠ 4*(Real.sqrt 3/2)^6 := by
  have h : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have h6 : (Real.sqrt 3)^6 = 27 := by
    calc
      _ = ((Real.sqrt 3)^2)^3 := by ring
      _ = _ := by rw [h]; norm_num
  simp only [div_pow,h6]
  norm_num

/-- At half filling the derivative of a product Bernoulli atom in coordinate
j is (2 b_j − 1)/32 for six bits. Average the two collision chiralities. -/
def halfJacobianNumerator (i j : Fin 6) : ℤ :=
  (List.range 64).foldl (fun acc a =>
    let s : Fin 64 := ⟨a % 64, Nat.mod_lt _ (by decide)⟩
    acc + (occupied (hexPlus s) i.val + occupied (hexMinus s) i.val) *
      (2*occupied s j.val-1)) 0

def halfJacobian (i j : Fin 6) : ℚ := (halfJacobianNumerator i j : ℚ) / 64

/-- Explicit circulant Jacobian obtained independently from the finite table. -/
def jacobianMatrix : Matrix (Fin 6) (Fin 6) ℚ :=
  !![13/16,1/8,0,-1/16,0,1/8;
     1/8,13/16,1/8,0,-1/16,0;
     0,1/8,13/16,1/8,0,-1/16;
     -1/16,0,1/8,13/16,1/8,0;
     0,-1/16,0,1/8,13/16,1/8;
     1/8,0,-1/16,0,1/8,13/16]

def numeratorMatrix : Matrix (Fin 6) (Fin 6) ℤ :=
  !![52,8,0,-4,0,8; 8,52,8,0,-4,0; 0,8,52,8,0,-4;
     -4,0,8,52,8,0; 0,-4,0,8,52,8; 8,0,-4,0,8,52]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem half_jacobian_numerator (i j : Fin 6) :
    halfJacobianNumerator i j = numeratorMatrix i j := by
  fin_cases i <;> fin_cases j <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem half_jacobian_table (i j : Fin 6) :
    halfJacobian i j = jacobianMatrix i j := by
  rw [halfJacobian,half_jacobian_numerator]
  fin_cases i <;> fin_cases j <;> norm_num [numeratorMatrix,jacobianMatrix]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem jacobian_decomposition :
    jacobianMatrix = triangleProjection + (5/8 : ℚ) • (1-triangleProjection) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [jacobianMatrix,triangleProjection,Matrix.add_apply,Matrix.sub_apply,
      Matrix.smul_apply,Matrix.one_apply]

/-- The mean-field map preserves the conserved sector and attenuates the
kinetic sector by 5/8, rather than deleting it as a projection does. -/
theorem jacobian_conserved_sector :
    triangleProjection * jacobianMatrix = triangleProjection := by
  rw [jacobian_decomposition]
  simp [mul_add,mul_sub,triangle_projection_idempotent]

theorem jacobian_kinetic_sector :
    (1-triangleProjection) * jacobianMatrix = (5/8 : ℚ) • (1-triangleProjection) := by
  have hp : (1-triangleProjection) * triangleProjection = 0 := by
    simp [sub_mul,triangle_projection_idempotent]
  have hq : (1-triangleProjection) * (1-triangleProjection) = 1-triangleProjection := by
    simp only [sub_mul,mul_sub,one_mul,mul_one,triangle_projection_idempotent]
    abel
  rw [jacobian_decomposition]
  simp [mul_add,hp,hq]

theorem jacobian_trace : jacobianMatrix.trace = 39/8 := by
  norm_num [jacobianMatrix,Matrix.trace,Matrix.diag,Fin.sum_univ_succ]

/-- The affine decomposition yields a polynomial identity: all eigenvalues
of the collision Jacobian, before streaming, lie among 1 and 5/8. -/
theorem jacobian_polynomial :
    (jacobianMatrix - 1) * (jacobianMatrix - (5/8 : ℚ) • 1) = 0 := by
  have h1 : jacobianMatrix - 1 = (-3/8 : ℚ) • (1-triangleProjection) := by
    rw [jacobian_decomposition]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [triangleProjection,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply]
  have h2 : jacobianMatrix - (5/8 : ℚ) • 1 = (3/8 : ℚ) • triangleProjection := by
    rw [jacobian_decomposition]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [triangleProjection,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply]
  rw [h1,h2,Matrix.smul_mul,Matrix.mul_smul]
  simp [sub_mul,triangle_projection_idempotent]

end Curvy.WaveComparison
