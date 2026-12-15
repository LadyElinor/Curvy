module

public import Curvy.Companions.Search
public import Curvy.Companions.Cost

/-! # The least relative gap at independent levels

The finite search minimizes an integer score. Here we identify the
quotient by a*b*d with the attained minimum over the original positive
primitive assignments, keeping both congruence and parity in the test.
-/

@[expose] public section
namespace Curvy.Companions.Chain
noncomputable section

variable (q : Chain)

def sixDistinct : Prop :=
  [q.a, q.b, q.d, q.a+q.b, q.b+q.d, q.a+q.b+q.d].Nodup

def span (x z : ℕ) : ℝ := (z : ℝ) / q.d - (x : ℝ) / q.a

def gaps : Set ℝ := {r | ∃ (m : Profile) (x y z : ℕ), m.positive ∧
  0 < x ∧ 0 < y ∧ 0 < z ∧ q.realizes m x y z ∧ q.reuses x y z ∧
  primitive x y z ∧ q.span x z = r}

def test (k l : ℕ) : Prop :=
  q.modulus ∣ q.α*k + q.β*l ∧
    (q.complete (k*q.minima.u) (l*q.minima.v)).sameParity

theorem test_iff {k l : ℕ} (hk : 0 < k) (hl : 0 < l) :
    q.test k l ↔ q.eligible k l := (levels_iff hk hl).symm

theorem optimum_exists : ∃ s : ℕ,
    (∃ k l : ℕ, 0 < k ∧ k ≤ 2*q.modulus ∧ 0 < l ∧ l ≤ 2*q.modulus ∧
      q.test k l ∧ q.score k l = s) ∧
    ∀ i j : ℕ, 0 < i → 0 < j → q.test i j → s ≤ q.score i j := by
  obtain ⟨k,l,hk,bk,hl,bl,h,minimal⟩ := q.bounded_optimum
  exact ⟨_, ⟨k,l,hk,bk,hl,bl,(q.test_iff hk hl).mpr h,rfl⟩,
    fun i j hi hj he => minimal i j hi hj ((q.test_iff hi hj).mp he)⟩

def minimumScore : ℕ := q.optimum_exists.choose

theorem optimum_spec :
    (∃ k l : ℕ, 0 < k ∧ k ≤ 2*q.modulus ∧ 0 < l ∧ l ≤ 2*q.modulus ∧
      q.test k l ∧ q.score k l = q.minimumScore) ∧
    ∀ i j : ℕ, 0 < i → 0 < j → q.test i j → q.minimumScore ≤ q.score i j :=
  q.optimum_exists.choose_spec

def gap : ℝ := (q.minimumScore : ℝ) / (q.a*q.b*q.d : ℕ)

theorem span_formula {m : Profile} {x y z : ℕ} (h : q.realizes m x y z) :
    q.span x z = ((q.d*m.u + q.a*m.v : ℕ) : ℝ) / (q.a*q.b*q.d : ℕ) := by
  have eq : q.a*q.b*z = q.b*q.d*x + (q.d*m.u + q.a*m.v) := by
    linarith only [congrArg (fun n => q.d*n) h.1, congrArg (fun n => q.a*n) h.2.1]
  have e : (q.a:ℝ)*q.b*z = (q.b:ℝ)*q.d*x + (q.d*m.u + q.a*m.v) := by exact_mod_cast eq
  have ha := q.ha
  have hb := q.hb
  have hd := q.hd
  unfold span
  push_cast
  field_simp
  linarith only [e]

theorem score_span {m : Profile} {x y z k l : ℕ} (h : q.realizes m x y z)
    (hu : m.u = k*q.minima.u) (hv : m.v = l*q.minima.v) :
    q.span x z = (q.score k l : ℝ) / (q.a*q.b*q.d : ℕ) := by
  rw [q.span_formula h, hu, hv, score]

/-- Every primitive compatible profile supplies two levels for the finite test. -/
theorem levels_of_feasible {m : Profile} (hm : m.positive) (hf : q.feasible m) :
    ∃ k l : ℕ, 0 < k ∧ 0 < l ∧ q.test k l ∧ m.u = k*q.minima.u ∧ m.v = l*q.minima.v := by
  have ad := ((primitive_spectrum hm).mp hf).2.1
  obtain ⟨k,hk⟩ := ad.1
  obtain ⟨l,hl⟩ := ad.2.1
  have hu : m.u = k*q.minima.u := hk.trans (Nat.mul_comm _ _)
  have hv : m.v = l*q.minima.v := hl.trans (Nat.mul_comm _ _)
  have pk : 0 < k := Nat.pos_of_ne_zero fun h =>
    hm.1.ne' (by rw [hu,h,zero_mul])
  have pl : 0 < l := Nat.pos_of_ne_zero fun h =>
    hm.2.1.ne' (by rw [hv,h,zero_mul])
  exact ⟨k,l,pk,pl,(q.test_iff pk pl).mpr ⟨m,hm,hu,hv,hf⟩,hu,hv⟩

/-- Exact characterization before restricting to the bounded search box. -/
theorem mem_gaps_iff (r : ℝ) :
    r ∈ q.gaps ↔ ∃ k l : ℕ, 0 < k ∧ 0 < l ∧ q.test k l ∧
      (q.score k l : ℝ) / (q.a*q.b*q.d : ℕ) = r := by
  constructor
  · rintro ⟨m,x,y,z,hm,hx,hy,hz,h,hr,hp,rfl⟩
    obtain ⟨k,l,hk,hl,he,hu,hv⟩ := q.levels_of_feasible hm ⟨x,y,z,hx,hy,hz,h,hr,hp⟩
    exact ⟨k,l,hk,hl,he,(q.score_span h hu hv).symm⟩
  · rintro ⟨k,l,hk,hl,he,rfl⟩
    obtain ⟨m,hm,hu,hv,x,y,z,hx,hy,hz,h,hr,hp⟩ := (q.test_iff hk hl).mp he
    exact ⟨m,x,y,z,hm,hx,hy,hz,h,hr,hp,q.score_span h hu hv⟩

theorem gap_isLeast : IsLeast q.gaps q.gap := by
  constructor
  · obtain ⟨k,l,hk,_,hl,_,he,eq⟩ := q.optimum_spec.1
    exact (q.mem_gaps_iff _).mpr ⟨k,l,hk,hl,he,by rw [eq,gap]⟩
  · intro r hr
    obtain ⟨k,l,hk,hl,he,rfl⟩ := (q.mem_gaps_iff r).mp hr
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (q.optimum_spec.2 _ _ hk hl he)) (by positivity)

theorem certificate {s : ℕ} (attained : (s : ℝ) / (q.a*q.b*q.d : ℕ) ∈ q.gaps)
    (lower : ∀ k l : ℕ, 0 < k → 0 < l → q.test k l → s ≤ q.score k l) :
    q.gap = (s : ℝ) / (q.a*q.b*q.d : ℕ) := by
  apply le_antisymm (q.gap_isLeast.2 attained)
  obtain ⟨k,l,hk,_,hl,_,he,eq⟩ := q.optimum_spec.1
  rw [gap, ← eq]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (lower k l hk hl he)) (by positivity)

end
end Curvy.Companions.Chain
