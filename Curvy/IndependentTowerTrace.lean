module

public import Curvy.RootTowerTrace
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Finite products of the normalized radical-tower coefficients

Each coordinate has the coefficient maps of `RootTowerTrace`. The joint maps
are their tensor products. In particular the reverse map is constructed by
zero extension at the finer depth followed by conditional averaging. This is
a projected product-measure model, not an identification of arithmetic
coefficients or a spectral multiplicity statement.
-/

@[expose] public section

namespace Curvy.IndependentTowerTrace

open Matrix

/-- A finite product, with a one-element empty product. -/
abbrev Power (X : Type) : ℕ → Type
  | 0 => Unit
  | r + 1 => Power X r × X

@[reducible] instance powerFintype {X : Type} [Fintype X] : (r : ℕ) → Fintype (Power X r)
  | 0 => inferInstanceAs (Fintype Unit)
  | r + 1 => by
    letI := powerFintype (X := X) r
    exact inferInstanceAs (Fintype (Power X r × X))

@[reducible] instance powerDecidableEq {X : Type} [DecidableEq X] :
    (r : ℕ) → DecidableEq (Power X r)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | r + 1 => by
    letI := powerDecidableEq (X := X) r
    exact inferInstanceAs (DecidableEq (Power X r × X))

/-- Tensor product of finite kernels, written directly on product indices. -/
def tensor {X Y U V : Type*} (A : Matrix X Y ℝ) (B : Matrix U V ℝ) :
    Matrix (X × U) (Y × V) ℝ := fun i j => A i.1 j.1 * B i.2 j.2

theorem tensor_mul {X Y Z U V W : Type*} [Fintype Y] [Fintype V]
    (A : Matrix X Y ℝ) (B : Matrix U V ℝ)
    (C : Matrix Y Z ℝ) (D : Matrix V W ℝ) :
    tensor A B * tensor C D = tensor (A * C) (B * D) := by
  ext i j
  simp only [Matrix.mul_apply, tensor, Fintype.sum_prod_type]
  rw [Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro v _
  ring

theorem tensor_trace {X Y : Type*} [Fintype X] [Fintype Y]
    (A : Matrix X X ℝ) (B : Matrix Y Y ℝ) :
    (tensor A B).trace = A.trace * B.trace := by
  simp only [Matrix.trace, Matrix.diag, tensor, Fintype.sum_prod_type,
    Finset.sum_mul_sum]

/-- Repeat a kernel once for each independently observed tower. -/
def powerKernel {X Y : Type} (A : Matrix X Y ℝ) :
    (r : ℕ) → Matrix (Power X r) (Power Y r) ℝ
  | 0 => fun _ _ => 1
  | r + 1 => tensor (powerKernel A r) A

theorem powerKernel_mul {X Y Z : Type} [Fintype Y]
    (A : Matrix X Y ℝ) (B : Matrix Y Z ℝ) (r : ℕ) :
    powerKernel A r * powerKernel B r = powerKernel (A * B) r := by
  induction r with
  | zero =>
    ext i j
    change (∑ _k : Unit, (1 : ℝ) * 1) = 1
    simp
  | succ r ih => simp only [powerKernel, tensor_mul, ih]

theorem powerKernel_trace {X : Type} [Fintype X] (A : Matrix X X ℝ) (r : ℕ) :
    (powerKernel A r).trace = A.trace ^ r := by
  induction r with
  | zero => simp [powerKernel, Matrix.trace, Matrix.diag, Power]
  | succ r ih => rw [powerKernel, tensor_trace, ih, pow_succ]

abbrev Digit := RootTowerTrace.Digit
abbrev Phase (r n : ℕ) := Power (Digit n) r

/-- The actual tensor product of the one-digit forward pullbacks. -/
def forward (r n m : ℕ) : Matrix (Phase r n) (Phase r n) ℝ :=
  powerKernel (DyadicResidues.returnMatrix n m) r

/-- Zero extension of each input cylinder on the finer joint grid. -/
def zeroExtension (r n m : ℕ) : Matrix (Phase r (n+m)) (Phase r n) ℝ :=
  powerKernel (RootTowerTrace.zeroExtension n m) r

/-- Independent conditional averaging in every observed digit. -/
noncomputable def conditionalMean (r n m : ℕ) :
    Matrix (Phase r n) (Phase r (n+m)) ℝ :=
  powerKernel (RootTowerTrace.conditionalMean n m) r

/-- Compression of the exact depth-raising, zero-extended inverse. -/
noncomputable def inverseCompression (r n m : ℕ) : Matrix (Phase r n) (Phase r n) ℝ :=
  conditionalMean r n m * zeroExtension r n m

theorem inverseCompression_product (r n m : ℕ) :
    inverseCompression r n m = powerKernel (RootTowerTrace.inverseCompression n m) r := by
  exact powerKernel_mul _ _ r

/-- These are traces of the constructed finite matrices, at every depth.
The empty family contributes one at both signs. -/
theorem signed_traces (r n m : ℕ) (hm : 0 < m) :
    (forward r n m).trace = 1 ∧
    (inverseCompression r n m).trace = (((2 : ℝ) ^ m)⁻¹) ^ r := by
  obtain ⟨hf, hb⟩ := RootTowerTrace.signed_traces n m hm
  constructor
  · rw [forward, powerKernel_trace, hf, one_pow]
  · rw [inverseCompression_product, powerKernel_trace, hb]

/-- Every added independent coordinate contributes another factor 2⁻ᵐ
to the normalized inverse trace. -/
theorem inverse_trace_successor (r n m : ℕ) (hm : 0 < m) :
    (inverseCompression (r+1) n m).trace =
      (inverseCompression r n m).trace * ((2 : ℝ) ^ m)⁻¹ := by
  rw [(signed_traces (r+1) n m hm).2, (signed_traces r n m hm).2, pow_succ]

/-- All four signed factors for two independent observed towers. -/
theorem two_towers_first_two_signed (n : ℕ) :
    ((forward 2 n 1).trace, (forward 2 n 2).trace,
      (inverseCompression 2 n 1).trace, (inverseCompression 2 n 2).trace) =
      (1, 1, 1/4, 1/16) := by
  obtain ⟨hf, hb⟩ := signed_traces 2 n 1 (by decide)
  obtain ⟨hf', hb'⟩ := signed_traces 2 n 2 (by decide)
  rw [hf, hb, hf', hb']
  norm_num

/-- Stability in root depth is separate from adding more observed towers. -/
theorem signed_trace_limit (r m : ℕ) (hm : 0 < m) :
    Filter.Tendsto (fun n : ℕ =>
      ((forward r n m).trace, (inverseCompression r n m).trace))
      Filter.atTop (nhds (1, (((2 : ℝ)^m)⁻¹)^r)) := by
  simp_rw [(signed_traces r _ m hm).1, (signed_traces r _ m hm).2]
  exact tendsto_const_nhds

/-- Pull an observable back while ignoring one additional coordinate. -/
def extend {X Y : Type*} (f : X → ℝ) : X × Y → ℝ := fun x => f x.1

/-- Forget the last coordinate using its normalized uniform mass. -/
noncomputable def marginal {X Y : Type*} [Fintype Y] (f : X × Y → ℝ) : X → ℝ :=
  fun x => (∑ y, f (x,y)) / Fintype.card Y

theorem tensor_extend {X Y : Type*} [Fintype X] [Fintype Y]
    (A : Matrix X X ℝ) (B : Matrix Y Y ℝ) (f : X → ℝ) (x : X) (y : Y) :
    (tensor A B).mulVec (extend f) (x,y) =
      A.mulVec f x * B.mulVec (fun _ => 1) y := by
  simp only [Matrix.mulVec, dotProduct, tensor, extend, Fintype.sum_prod_type, mul_one]
  rw [Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem marginal_tensor_extend {X Y : Type*} [Fintype X] [Fintype Y]
    (A : Matrix X X ℝ) (B : Matrix Y Y ℝ) (f : X → ℝ) (x : X) :
    marginal ((tensor A B).mulVec (extend f)) x =
      A.mulVec f x * ((∑ y, B.mulVec (fun _ => 1) y) / Fintype.card Y) := by
  simp only [marginal, tensor_extend, ← Finset.mul_sum, mul_div_assoc]

/-- The mean inverse image of the constant one records the support fraction. -/
theorem inverse_mean_one (n m : ℕ) :
    (∑ x, (RootTowerTrace.inverseCompression n m).mulVec (fun _ => 1) x) /
      Fintype.card (Digit n) = ((2 : ℝ)^m)⁻¹ := by
  simp only [RootTowerTrace.inverseCompression_eq, Matrix.mulVec, dotProduct,
    Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, DyadicResidues.returnMatrix, mul_one]
  rw [Finset.sum_comm]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc : (Fintype.card (Digit n) : ℝ) ≠ 0 := by
    simp [Digit, RootTowerTrace.Digit, ZMod.card]
  exact mul_div_cancel_left₀ _ hc

/-- Forward pullback is compatible with adding an unobserved coordinate. -/
theorem forward_extend (r n m : ℕ) (f : Phase r n → ℝ) :
    (forward (r+1) n m).mulVec (extend f) = extend ((forward r n m).mulVec f) := by
  funext ⟨x,y⟩
  change (tensor (forward r n m) (DyadicResidues.returnMatrix n m)).mulVec (extend f) (x,y) = _
  rw [tensor_extend]
  simp [DyadicResidues.returnMatrix_apply, extend]

/-- The backward map fails the corresponding normalized marginal consistency:
forgetting a newly observed coordinate leaves an extra factor 2⁻ᵐ. -/
theorem inverse_marginal_extend (r n m : ℕ) (f : Phase r n → ℝ) :
    marginal ((inverseCompression (r+1) n m).mulVec (extend f)) =
      fun x => (inverseCompression r n m).mulVec f x * ((2 : ℝ)^m)⁻¹ := by
  funext x
  rw [inverseCompression_product]
  change marginal ((tensor (powerKernel (RootTowerTrace.inverseCompression n m) r)
    (RootTowerTrace.inverseCompression n m)).mulVec (extend f)) x = _
  rw [marginal_tensor_extend, inverse_mean_one, ← inverseCompression_product]

/-- In this model, at every positive inverse return, increasing the number
of independent observed towers sends the finite traces to zero. This is not
an assertion of an operator trace on an infinite product. -/
theorem inverse_trace_tendsto_zero (n m : ℕ) (hm : 0 < m) :
    Filter.Tendsto (fun r : ℕ => (inverseCompression r n m).trace)
      Filter.atTop (nhds 0) := by
  simp_rw [(signed_traces _ n m hm).2]
  apply tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
  exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num) hm.ne')

end Curvy.IndependentTowerTrace
