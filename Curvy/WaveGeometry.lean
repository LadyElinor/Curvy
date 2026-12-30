module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.NoZeroSMulDivisors.Pi
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin

/-! # Finite isotropy and phase-preserving collision controls
These are finite geometric identities, not an electromagnetic or arithmetic
realization. The triangular stencil is scaled by (2, 2 / sqrt 3).
-/

@[expose] public section
namespace Curvy.WaveGeometry

/-- The second moment in scaled triangular coordinates. -/
theorem triangle_second (x y : ℝ) :
    (2*x)^2+(x+y)^2+(-x+y)^2+(-2*x)^2+(-x-y)^2+(x-y)^2
      = 4*(3*x^2+y^2) := by ring

/-- The fourth moment is radial after undoing the coordinate scaling. -/
theorem triangle_fourth (x y : ℝ) :
    (2*x)^4+(x+y)^4+(-x+y)^4+(-2*x)^4+(-x-y)^4+(x-y)^4
      = 4*(3*x^2+y^2)^2 := by ring

theorem triangle_physical_fourth (x y : ℝ) :
    x^4+(x/2+Real.sqrt 3*y/2)^4+(-x/2+Real.sqrt 3*y/2)^4+
    (-x)^4+(-x/2-Real.sqrt 3*y/2)^4+(x/2-Real.sqrt 3*y/2)^4
      = (9/4)*(x^2+y^2)^2 := by
  have h : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  calc
    _ = (1/16) * ((2*x)^4+(x+Real.sqrt 3*y)^4+(-x+Real.sqrt 3*y)^4+
         (-2*x)^4+(-x-Real.sqrt 3*y)^4+(x-Real.sqrt 3*y)^4) := by ring
    _ = _ := by rw [triangle_fourth, mul_pow, h]; ring

theorem square_fourth (x y : ℝ) :
    x^4+y^4+(-x)^4+(-y)^4 = 2*(x^4+y^4) := by ring

/-- The square fourth moment is not radial: normalized axis and diagonal. -/
theorem square_fourth_anisotropy :
    (2 : ℝ)*(1^4+0^4) ≠ 2*((Real.sqrt 2/2)^4+(Real.sqrt 2/2)^4) := by
  have h : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have h4 : (Real.sqrt 2)^4 = 4 := by
    calc
      _ = ((Real.sqrt 2)^2)^2 := by ring
      _ = _ := by rw [h]; norm_num
  rw [div_pow, h4]
  norm_num

/-- Exact rational moment projections for four and six channels, in cyclic
order. Entries are (1 + 2*(v_i dot v_j))/n. -/
def squareProjection : Matrix (Fin 4) (Fin 4) ℚ :=
  !![3/4,1/4,-1/4,1/4; 1/4,3/4,1/4,-1/4;
    -1/4,1/4,3/4,1/4; 1/4,-1/4,1/4,3/4]

def triangleProjection : Matrix (Fin 6) (Fin 6) ℚ :=
  !![1/2,1/3,0,-1/6,0,1/3;
    1/3,1/2,1/3,0,-1/6,0;
    0,1/3,1/2,1/3,0,-1/6;
    -1/6,0,1/3,1/2,1/3,0;
    0,-1/6,0,1/3,1/2,1/3;
    1/3,0,-1/6,0,1/3,1/2]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem square_projection_idempotent : squareProjection*squareProjection=squareProjection := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [squareProjection,Matrix.mul_apply,Fin.sum_univ_succ]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem triangle_projection_idempotent :
    triangleProjection*triangleProjection=triangleProjection := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [triangleProjection,Matrix.mul_apply,Fin.sum_univ_succ]

theorem moment_projection_traces :
    squareProjection.trace = 3 ∧ triangleProjection.trace = 3 := by
  constructor <;> norm_num [Matrix.trace,Matrix.diag,squareProjection,
    triangleProjection,Fin.sum_univ_succ]

theorem reflection_not_population_map :
    ((2 : ℚ) • squareProjection - 1) 2 0 < 0 ∧
    ((2 : ℚ) • triangleProjection - 1) 3 0 < 0 := by
  constructor <;> norm_num [squareProjection,triangleProjection, Matrix.one_apply,
    Matrix.sub_apply, Matrix.smul_apply]

/-- One explicit FHP-inspired six-velocity Boolean collision. Opposed pairs,
opposed holes, and alternating triples; no rest channel. -/
def hexPlus (s : Fin 64) : Fin 64 :=
  match s.val with
  | 9 => 18 | 18 => 36 | 36 => 9
  | 54 => 45 | 45 => 27 | 27 => 54
  | 21 => 42 | 42 => 21
  | _ => s

def hexMinus (s : Fin 64) : Fin 64 :=
  match s.val with
  | 9 => 36 | 18 => 9 | 36 => 18
  | 54 => 27 | 45 => 54 | 27 => 45
  | 21 => 42 | 42 => 21
  | _ => s

def hexCollision (positive : Bool) (s : Fin 64) : Fin 64 :=
  if positive then hexPlus s else hexMinus s

def occupied (s : Fin 64) (i : Nat) : ℤ :=
  if s.val.testBit i then 1 else 0

def hexMass (s : Fin 64) : ℤ :=
  occupied s 0 + occupied s 1 + occupied s 2 + occupied s 3 +
  occupied s 4 + occupied s 5

def hexMomentumX (s : Fin 64) : ℤ :=
  occupied s 0 - occupied s 2 - occupied s 3 + occupied s 5

def hexMomentumY (s : Fin 64) : ℤ :=
  occupied s 1 + occupied s 2 - occupied s 4 - occupied s 5

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem hex_collision_conserves :
    ∀ (positive : Bool) (s : Fin 64),
      hexMass (hexCollision positive s) = hexMass s ∧
      hexMomentumX (hexCollision positive s) = hexMomentumX s ∧
      hexMomentumY (hexCollision positive s) = hexMomentumY s := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem hex_collision_inverse :
    ∀ (positive : Bool) (s : Fin 64),
      hexCollision (!positive) (hexCollision positive s) = s := by decide

/-- Nonnegative orthogonal columns cannot share a positive coordinate. -/
theorem no_positive_overlap {ι : Type*} [Fintype ι] (u v : ι → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (horth : ∑ i, u i * v i = 0) (i : ι) :
    u i = 0 ∨ v i = 0 := by
  classical
  have hle : u i * v i ≤ ∑ j, u j * v j :=
    Finset.single_le_sum (fun j _ => mul_nonneg (hu j) (hv j)) (Finset.mem_univ i)
  rw [horth] at hle
  exact mul_eq_zero.mp (le_antisymm hle (mul_nonneg (hu i) (hv i)))

/-- Nonnegative row-stochastic matrices with orthogonal columns cannot mix.
Every row consists of one 1 and zeros. For a square unitary matrix, invertibility
then makes it a permutation matrix. -/
theorem nonnegative_stochastic_row_is_basis {ι : Type*} [Fintype ι]
    (A : ι → ι → ℝ) (hn : ∀ i j, 0 ≤ A i j)
    (hrow : ∀ i, ∑ j, A i j = 1)
    (horth : ∀ j k, j ≠ k → ∑ i, A i j * A i k = 0) (i : ι) :
    ∃ j, A i j = 1 ∧ ∀ k, k ≠ j → A i k = 0 := by
  classical
  by_cases h : ∃ j, A i j ≠ 0
  · obtain ⟨j,hj⟩ := h
    have hother : ∀ k, k ≠ j → A i k = 0 := by
      intro k hk
      exact (no_positive_overlap (fun r => A r j) (fun r => A r k)
        (fun r => hn r j) (fun r => hn r k) (horth j k (Ne.symm hk)) i).resolve_left hj
    refine ⟨j, ?_, hother⟩
    have heq : (∑ k, A i k) = A i j :=
      Finset.sum_eq_single j (fun k _ hk => hother k hk) (by simp)
    exact heq.symm.trans (hrow i)
  · push Not at h
    have h0 : (∑ k, A i k) = 0 := by simp [h]
    linarith [hrow i]

/-- The stochastic assumption is unnecessary if rows have squared norm one.
These are the row/column relations of a real nonnegative orthogonal matrix. -/
theorem nonnegative_orthogonal_row_is_basis {ι : Type*} [Fintype ι]
    (A : ι → ι → ℝ) (hn : ∀ i j, 0 ≤ A i j)
    (hnorm : ∀ i, ∑ j, (A i j)^2 = 1)
    (horth : ∀ j k, j ≠ k → ∑ i, A i j * A i k = 0) (i : ι) :
    ∃ j, A i j = 1 ∧ ∀ k, k ≠ j → A i k = 0 := by
  classical
  by_cases h : ∃ j, A i j ≠ 0
  · obtain ⟨j,hj⟩ := h
    have hother : ∀ k, k ≠ j → A i k = 0 := by
      intro k hk
      exact (no_positive_overlap (fun r => A r j) (fun r => A r k)
        (fun r => hn r j) (fun r => hn r k) (horth j k (Ne.symm hk)) i).resolve_left hj
    have heq : (∑ k, (A i k)^2) = (A i j)^2 :=
      Finset.sum_eq_single j (fun k _ hk => by rw [hother k hk,zero_pow (by decide)]) (by simp)
    have hsq : (A i j)^2 = 1 := heq.symm.trans (hnorm i)
    refine ⟨j, ?_, hother⟩
    have hf : (A i j-1)*(A i j+1) = 0 := by nlinarith only [hsq]
    rcases mul_eq_zero.mp hf with h₁ | h₂
    · linarith
    · linarith [hn i j]
  · push Not at h
    have h0 : (∑ k, (A i k)^2) = 0 := by simp [h]
    linarith [hnorm i]

section Coin
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Keep the projected sector; multiply the orthogonal complement by a phase. -/
def coin (P : Matrix ι ι ℂ) (α : ℂ) : Matrix ι ι ℂ := P + α • (1-P)

theorem coin_preserves_projection (P : Matrix ι ι ℂ) (hp : P*P=P) (α : ℂ) :
    P * coin P α = P := by
  simp [coin, mul_add, mul_sub, hp]

/-- The map Q onto its image intertwines the even coin with scalar
multiplication by alpha on the odd contrast sector. -/
theorem coin_contrast (P : Matrix ι ι ℂ) (hp : P*P=P) (α : ℂ) :
    (1-P) * coin P α = α • (1-P) := by
  have hqp : (1-P) * P = 0 := by simp [sub_mul,hp]
  have hqq : (1-P) * (1-P) = 1-P := by
    simp only [sub_mul,mul_sub,one_mul,mul_one,hp]
    abel
  simp [coin,mul_add,hqp,hqq]

/-- A refinement or restriction map intertwining projections intertwines all
coins with a common phase. This does not assert that an arithmetic refinement
has this property; it is the checkable condition for it. -/
theorem coin_intertwines {κ : Type*} [Fintype κ] [DecidableEq κ]
    (P : Matrix ι ι ℂ) (P' : Matrix κ κ ℂ) (R : Matrix κ ι ℂ)
    (h : R*P = P'*R) (α : ℂ) :
    R * coin P α = coin P' α * R := by
  simp [coin, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_sub, Matrix.sub_mul, h]

theorem coin_gram (P : Matrix ι ι ℂ) (hp : P*P=P)
    (hs : P.conjTranspose = P) (α : ℂ) :
    (coin P α).conjTranspose * coin P α =
      P + (star α * α) • (1-P) := by
  have hpq : P * (1-P) = 0 := by simp [mul_sub,hp]
  have hqp : (1-P) * P = 0 := by simp [sub_mul,hp]
  have hqq : (1-P) * (1-P) = 1-P := by
    simp only [sub_mul,mul_sub,one_mul,mul_one,hp]
    abel
  unfold coin
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_one, hs, add_mul, mul_add, mul_add]
  simp only [mul_smul_comm, smul_mul_assoc, hp, hpq, hqp, hqq, smul_zero,
    add_zero, zero_add, smul_smul]
  rw [mul_comm α (star α)]

theorem coin_unitary_of_phase (P : Matrix ι ι ℂ) (hp : P*P=P)
    (hs : P.conjTranspose = P) (α : ℂ) (ha : star α * α = 1) :
    (coin P α).conjTranspose * coin P α = 1 := by
  rw [coin_gram P hp hs, ha, one_smul]
  abel

/-- For a nontrivial orthogonal complement the phase law is necessary as well. -/
theorem coin_unitary_iff (P : Matrix ι ι ℂ) (hp : P*P=P)
    (hs : P.conjTranspose=P) (hq : (1-P : Matrix ι ι ℂ) ≠ 0) (α : ℂ) :
    (coin P α).conjTranspose * coin P α = 1 ↔ star α * α = 1 := by
  constructor
  · intro h
    have heq : P + (star α * α) • (1-P) = 1 := (coin_gram P hp hs α).symm.trans h
    have h' : (star α * α) • (1-P) = 1-P := by
      apply add_left_cancel (a := P)
      calc
        _ = 1 := heq
        _ = _ := by abel
    have hzero : (star α * α - 1) • (1-P) = 0 := by
      rw [sub_smul, one_smul, h', sub_self]
    have ha : star α * α - 1 = 0 := (smul_eq_zero.mp hzero).resolve_right hq
    exact sub_eq_zero.mp ha
  · exact coin_unitary_of_phase P hp hs α

/-- Iterating keeps the common sector fixed and powers only the complement. -/
theorem coin_pow (P : Matrix ι ι ℂ) (hp : P*P=P) (α : ℂ) (m : ℕ) :
    (coin P α)^m = P + α^m • (1-P) := by
  have hpq : P * (1-P) = 0 := by simp [mul_sub,hp]
  have hqp : (1-P) * P = 0 := by simp [sub_mul,hp]
  have hqq : (1-P) * (1-P) = 1-P := by
    simp only [sub_mul,mul_sub,one_mul,mul_one,hp]
    abel
  induction m with
  | zero =>
    simp only [pow_zero,one_smul]
    abel
  | succ m ih =>
    rw [pow_succ,ih,coin,add_mul,mul_add,mul_add]
    simp only [mul_smul_comm,smul_mul_assoc,hp,hpq,hqp,hqq,smul_zero,add_zero,
      zero_add,smul_smul,pow_succ]
    rw [mul_comm α (α^m)]

/-- Keeping the contrast sector changes the ordinary return trace. A separate
graded cancellation must account for it in any packet interpretation. -/
theorem coin_trace_pow (P : Matrix ι ι ℂ) (hp : P*P=P) (α : ℂ) (m : ℕ) :
    ((coin P α)^m).trace = P.trace + α^m*(1-P).trace := by
  rw [coin_pow P hp, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]

/-- If the same contrast return is supplied in degree one, its trace
cancels. This is an algebraic receipt conditional on the matched complex. -/
theorem matched_contrast_trace (P : Matrix ι ι ℂ) (hp : P*P=P) (α : ℂ) (m : ℕ) :
    ((coin P α)^m).trace - α^m*(1-P).trace = P.trace := by
  rw [coin_trace_pow P hp]
  ring

end Coin

/-- In orthogonal mode coordinates the norm loss is exactly determined by
the modulus of the contrast multiplier. This is not a probability law. -/
theorem mode_energy_loss (α z w : ℂ) :
    (Complex.normSq z + Complex.normSq w) -
      (Complex.normSq z + Complex.normSq (α*w)) =
        (1-Complex.normSq α)*Complex.normSq w := by
  rw [Complex.normSq_mul]
  ring

theorem mode_energy_iff (α : ℂ) :
    (∀ z w : ℂ, Complex.normSq z + Complex.normSq (α*w) =
      Complex.normSq z + Complex.normSq w) ↔ Complex.normSq α = 1 := by
  constructor
  · intro h
    simpa using h 0 1
  · intro h z w
    rw [Complex.normSq_mul,h,one_mul]

/-- A phase multiplier cannot by itself provide a damped arithmetic weight. -/
theorem phase_power_norm (α : ℂ) (h : Complex.normSq α = 1) (m : ℕ) :
    Complex.normSq (α^m) = 1 := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ,Complex.normSq_mul,ih,h,one_mul]

/-- The unnormalized complex beam splitter B(a,b)=(a+i b, i a+b).
Writing real components explicitly, its squared norm doubles. Scaling by
one over sqrt 2 therefore gives an isometry. -/
theorem beam_splitter_scaled_norm (a b c d : ℝ) :
    (a-d)^2+(b+c)^2+(c-b)^2+(d+a)^2 =
      2*(a^2+b^2+c^2+d^2) := by ring

end Curvy.WaveGeometry
