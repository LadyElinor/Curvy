module

public import Curvy.Companions.Reduction

/-! # Completing two inner determinants

For prescribed inner determinants the two outer ones are forced.
When the inner determinants use a common multiple of their separate
minima, the possible multipliers have an exact least positive generator.
-/

@[expose] public section
namespace Curvy.Companions.Chain
noncomputable section

variable (q : Chain)

/-- The floor quotients are actual outer determinants only under divisibility. -/
def complete (u v : ℕ) : Profile := ⟨u,v,q.leftNum u v / q.b,q.rightNum u v / q.b⟩

def joins (u v : ℕ) : Prop :=
  ∃ m : Profile, m.positive ∧ m.u = u ∧ m.v = v ∧ q.feasible m

variable {q} {u v : ℕ} {m : Profile}

theorem balanced.forced (h : q.balanced m) : q.complete m.u m.v = m := by
  unfold complete leftNum rightNum
  rw [← h.1,← h.2,Nat.mul_div_cancel_left _ q.hb,Nat.mul_div_cancel_left _ q.hb]

lemma complete_data (hu : 0 < u) (hv : 0 < v)
    (l : q.b*q.minima.w ∣ q.leftNum u v) (r : q.b*q.minima.t ∣ q.rightNum u v) :
    (q.complete u v).positive ∧ q.balanced (q.complete u v) ∧
      q.minima.w ∣ (q.complete u v).w ∧ q.minima.t ∣ (q.complete u v).t := by
  have hl := dvd_trans (dvd_mul_right _ _) l
  have hr := dvd_trans (dvd_mul_right _ _) r
  have lp : 0 < q.leftNum u v := Nat.add_pos_left (Nat.mul_pos q.hd hu) _
  have rp : 0 < q.rightNum u v := Nat.add_pos_right _ (Nat.mul_pos q.ha hv)
  exact ⟨⟨hu,hv,Nat.div_pos (Nat.le_of_dvd lp hl) q.hb,
    Nat.div_pos (Nat.le_of_dvd rp hr) q.hb⟩,
    ⟨Nat.mul_div_cancel' hl,Nat.mul_div_cancel' hr⟩,
    Nat.dvd_div_of_mul_dvd l,Nat.dvd_div_of_mul_dvd r⟩

/-- No search over outer levels or translations is needed for this test. -/
theorem joins_iff (hu : 0 < u) (hv : 0 < v) :
    q.joins u v ↔
      q.minima.u ∣ u ∧ q.minima.v ∣ v ∧
      q.b*q.minima.w ∣ q.leftNum u v ∧ q.b*q.minima.t ∣ q.rightNum u v ∧
      (q.complete u v).sameParity := by
  constructor
  · rintro ⟨m,hm,rfl,rfl,h⟩
    obtain ⟨g,⟨a,b,c,d⟩,hp⟩ := (primitive_spectrum hm).mp h
    rw [g.forced]
    refine ⟨a,b,?_,?_,hp⟩
    · unfold leftNum; rw [← g.1]; exact Nat.mul_dvd_mul_left _ c
    · unfold rightNum; rw [← g.2]; exact Nat.mul_dvd_mul_left _ d
  · rintro ⟨a,b,l,r,p⟩
    obtain ⟨hm,he,c,d⟩ := complete_data hu hv l r
    exact ⟨_,hm,rfl,rfl,(primitive_spectrum hm).mpr ⟨he,⟨a,b,c,d⟩,p⟩⟩

theorem levels_iff {k l : ℕ} (hk : 0 < k) (hl : 0 < l) :
    q.joins (k*q.minima.u) (l*q.minima.v) ↔
      q.modulus ∣ q.α*k + q.β*l ∧ (q.complete (k*q.minima.u) (l*q.minima.v)).sameParity := by
  rw [joins_iff (Nat.mul_pos hk q.minima_pos.1) (Nat.mul_pos hl q.minima_pos.2.1),
    and_iff_right (dvd_mul_left _ _),and_iff_right (dvd_mul_left _ _),
    ← and_assoc,q.reduction]

/-- Reduced denominator of n/d. -/
def denom (d n : ℕ) := d / d.gcd n

lemma denom_pos {d : ℕ} (hd : 0 < d) (n : ℕ) : 0 < denom d n :=
  Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ hd)

lemma denom_dvd {d : ℕ} (hd : 0 < d) (n k : ℕ) :
    denom d n ∣ k ↔ d ∣ k*n := by
  have hg := Nat.gcd_pos_of_pos_left n hd
  have hc := Nat.coprime_div_gcd_div_gcd hg
  have eq : denom d n ∣ k * (n / d.gcd n) ↔ d ∣ k*n := by
    rw [← Nat.mul_dvd_mul_iff_left hg,denom,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
      mul_left_comm, Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
  exact ⟨fun h => eq.mp (dvd_mul_of_dvd_left h _),
    fun h => hc.dvd_of_dvd_mul_right (eq.mpr h)⟩

variable (q)

def leftBase := q.leftNum q.minima.u q.minima.v
def rightBase := q.rightNum q.minima.u q.minima.v

def period := denom q.modulus (q.α+q.β)

theorem period_pos : 0 < q.period := denom_pos q.modulus_pos _

def atLevel (k : ℕ) := q.complete (k*q.minima.u) (k*q.minima.v)

open scoped Classical
def primitivePeriod := if (q.atLevel q.period).sameParity then
    q.period else q.period*2

lemma left_scale (k : ℕ) : q.leftNum (k*q.minima.u) (k*q.minima.v) = k*q.leftBase := by
  unfold leftBase leftNum; ring

lemma right_scale (k : ℕ) : q.rightNum (k*q.minima.u) (k*q.minima.v) = k*q.rightBase := by
  unfold rightBase rightNum; ring

theorem period_dvd (k : ℕ) :
    q.period ∣ k ↔ q.b*q.minima.w ∣ q.leftNum (k*q.minima.u) (k*q.minima.v) ∧
      q.b*q.minima.t ∣ q.rightNum (k*q.minima.u) (k*q.minima.v) := by
  rw [period,denom_dvd q.modulus_pos,q.reduction,mul_comm k,add_mul]

lemma at_multiple (i : ℕ) :
    q.atLevel (q.period*i) = (q.atLevel q.period).scale i := by
  have h := (q.period_dvd _).mp (dvd_refl _)
  rw [q.left_scale,q.right_scale] at h
  unfold atLevel complete Profile.scale
  simp only [q.left_scale,q.right_scale]
  rw [mul_comm q.period i,mul_assoc,mul_assoc,mul_assoc,mul_assoc,
    Nat.mul_div_assoc i (dvd_trans (dvd_mul_right _ _) h.1),
    Nat.mul_div_assoc i (dvd_trans (dvd_mul_right _ _) h.2)]

/-- Exact spectrum of common inner multipliers, allowing the two outer
determinants to take any positive admissible values. -/
theorem shared_iff {k : ℕ} (hk : 0 < k) :
    q.joins (k*q.minima.u) (k*q.minima.v) ↔ q.primitivePeriod ∣ k := by
  rw [joins_iff (Nat.mul_pos hk q.minima_pos.1) (Nat.mul_pos hk q.minima_pos.2.1),
    and_iff_right (dvd_mul_left _ _),and_iff_right (dvd_mul_left _ _),
    ← and_assoc,← q.period_dvd]
  change q.period ∣ k ∧ (q.atLevel k).sameParity ↔ _
  by_cases hd : q.period ∣ k
  · obtain ⟨i,rfl⟩ := hd
    rw [and_iff_right (dvd_mul_right _ _),q.at_multiple,Profile.scale_parity]
    unfold primitivePeriod
    split
    · exact iff_of_true (.inl (by tauto)) (dvd_mul_right _ _)
    · rw [Nat.mul_dvd_mul_iff_left q.period_pos]; tauto
  · have h : q.period ∣ q.primitivePeriod := by
      unfold primitivePeriod
      split <;> simp
    exact iff_of_false (fun g => hd g.1) (fun g => hd (dvd_trans h g))

theorem exists_shared :
    ∃ k : ℕ, 0 < k ∧ q.joins (k*q.minima.u) (k*q.minima.v) := by
  have hk : 0 < q.primitivePeriod := by
    have := q.period_pos
    unfold primitivePeriod
    split <;> positivity
  exact ⟨_,hk,(q.shared_iff hk).mpr (dvd_refl _)⟩

end
end Curvy.Companions.Chain
