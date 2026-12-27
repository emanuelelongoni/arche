import Arche.Lessons.Astra.ClaimsDevTopFiltersNetsSufficeManyEarlyStages1.Oscillation
import Arche.Lessons.Astra.ClaimsDevTopFiltersNetsSufficeManyEarlyStages1.Reciprocal

namespace Arche.Lessons.Astra.ClaimsDevTopFiltersNetsSufficeManyEarlyStages1.Fractions

open Filter Set Topology

/-- Row r has denominator r + 2 and contains r + 1 entries. -/
def start : ℕ → ℕ
  | 0 => 0
  | r+1 => start r + (r+1)

lemma inc : StrictMono start := strictMono_nat_of_lt_succ fun n => by
  rw [start]; omega

lemma available (i : ℕ) : ∃ r, i < start (r+1) :=
  ⟨i, (Nat.lt_succ_self i).trans_le (inc.id_le (i+1))⟩

def row (i : ℕ) := Nat.find (available i)

noncomputable def seq (i : ℕ) : ℝ :=
  ((i - start (row i) + 1 : ℕ) : ℝ) / ((row i : ℝ) + 2)

theorem entry (r j : ℕ) (hj : j ≤ r) :
    seq (start r + j) = ((j : ℝ) + 1) / ((r : ℝ) + 2) := by
  have hr : row (start r + j) = r := by
    refine (Nat.find_eq_iff _).mpr ⟨by rw [start]; omega, fun n hn => ?_⟩
    exact not_lt.mpr ((inc.monotone (Nat.succ_le_of_lt hn)).trans (Nat.le_add_right _ _))
  simp [seq, hr]

theorem limits (x : ℝ) : MapClusterPt x atTop seq ↔ x ∈ Icc (0 : ℝ) 1 := by
  constructor
  · intro h
    refine isClosed_Icc.mem_of_mapClusterPt h (.of_forall fun i => ?_)
    have hi : i < start (row i + 1) := Nat.find_spec (available i)
    rw [start] at hi
    have hj : i - start (row i) + 1 ≤ row i + 2 := by omega
    refine ⟨by unfold seq; positivity, ?_⟩
    unfold seq
    rw [div_le_iff₀ (by positivity), one_mul]
    exact_mod_cast hj
  · rintro ⟨hx, h1⟩
    rw [mapClusterPt_iff_frequently]
    intro s hs
    obtain ⟨ε, hε, sub⟩ := Metric.mem_nhds_iff.mp hs
    rw [frequently_atTop]
    intro i
    obtain ⟨k, hk⟩ := exists_nat_gt (2/ε)
    let r := max i k
    have hi : i ≤ r := le_max_left _ _
    have big : 2 < (r : ℝ) * ε := (div_lt_iff₀ hε).mp
      (hk.trans_le (by exact_mod_cast (show k ≤ r from le_max_right _ _)))
    let j := ⌊(r : ℝ)*x⌋₊
    have low : (j : ℝ) ≤ r*x := Nat.floor_le (by positivity)
    have high : (r : ℝ)*x < j + (1 : ℝ) := Nat.lt_floor_add_one _
    have hj : j ≤ r := by
      have : (j : ℝ) ≤ (r : ℝ) := low.trans (mul_le_of_le_one_right (by positivity) h1)
      exact_mod_cast this
    refine ⟨start r + j, (hi.trans (inc.id_le r)).trans (Nat.le_add_right _ _), sub ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, entry r j hj, abs_lt]
    have pos : 0 < (r : ℝ) + 2 := by positivity
    constructor
    · rw [lt_sub_iff_add_lt, lt_div_iff₀ pos]
      nlinarith
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ pos]
      nlinarith

example : seq 0 = 1/2 ∧ seq 1 = 1/3 ∧ seq 2 = 2/3 := by
  have h := entry 0 0 le_rfl
  have i := entry 1 0 (by decide)
  have j := entry 1 1 le_rfl
  norm_num [start] at h i j
  exact ⟨h,i,j⟩

theorem certificate :
    (∀ x : ℝ, MapClusterPt x atTop (fun n : ℕ => (-1 : ℝ)^n * (1 + 1 / n)) ↔
      x = 1 ∨ x = -1) ∧
    (∀ r j : ℕ, j ≤ r → seq (start r + j) = ((j : ℝ) + 1) / ((r : ℝ) + 2)) ∧
    (∀ x : ℝ, MapClusterPt x atTop seq ↔ x ∈ Icc (0 : ℝ) 1) ∧
    (∀ x : ℝ, MapClusterPt x atTop Reciprocal.seq ↔ x = 0) ∧
    ¬ ∃ x : ℝ, Tendsto Reciprocal.seq atTop (𝓝 x) :=
  ⟨Oscillation.oscillation, entry, limits, Reciprocal.reciprocal⟩

end Arche.Lessons.Astra.ClaimsDevTopFiltersNetsSufficeManyEarlyStages1.Fractions
