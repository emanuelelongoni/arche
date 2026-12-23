import Mathlib
open MeasureTheory MeasureTheory.Measure Module Matrix Set Filter
open scoped ENNReal Pointwise Topology
noncomputable section
namespace Arche.Lessons.LatticePoints.Refuted

def L := Submodule.span ℤ ({1, Real.sqrt 2} : Set ℝ)

lemma member (x : ℝ) : x ∈ L ↔ ∃ a b : ℤ, a + b * Real.sqrt 2 = x := by
  simp [L, Submodule.mem_span_pair]

lemma closedMul {x y : ℝ} (hx : x ∈ L) (hy : y ∈ L) : x*y ∈ L := by
  obtain ⟨a,b,rfl⟩ := (member _).mp hx
  obtain ⟨c,d,rfl⟩ := (member _).mp hy
  apply (member _).mpr
  refine ⟨a*c+2*b*d,a*d+b*c,?_⟩
  push_cast
  linear_combination - (b : ℝ) * d * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

/-- geo.lattice.false-discrete.witness. Powers in the two-generator subgroup. -/
theorem powers :
    ((L : Set ℝ) ∩ Icc 0 1).Infinite ∧
    (∀ a b : ℚ, (a : ℝ) + b * Real.sqrt 2 = 0 → a = 0 ∧ b = 0) ∧
    (∃ a b : ℝ, b ≠ 0 ∧ a + b * Real.sqrt 2 = 0) := by
  have sq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  let t := Real.sqrt 2 - 1
  have hp : 0 < t := by unfold t; nlinarith [Real.sqrt_nonneg 2]
  have hu : t < 1 := by unfold t; nlinarith
  have ht : t ∈ L := (member _).mpr ⟨-1,1,by simp [t]; ring⟩
  have mem (k : ℕ) : t^k ∈ L := by
    induction k with
    | zero => exact (member _).mpr ⟨1,0,by simp⟩
    | succ k ih => rw [pow_succ]; exact closedMul ih ht
  refine ⟨(infinite_range_of_injective (pow_right_strictAnti₀ hp hu).injective).mono ?_,
    ?_, ⟨-Real.sqrt 2, 1, one_ne_zero, by ring⟩⟩
  · rintro _ ⟨k,rfl⟩
    exact ⟨mem k, (pow_pos hp k).le, pow_le_one₀ hp.le hu.le⟩
  · intro a b h
    by_cases hb : b = 0
    · simp [hb] at h
      exact ⟨h,hb⟩
    exfalso
    apply irrational_sqrt_two.ne_rat (-a/b)
    push_cast
    apply (eq_div_iff (by exact_mod_cast hb : (b : ℝ) ≠ 0)).mpr
    linarith

def strip : Set (ℝ × ℝ) := Icc 0 100 ×ˢ Icc (1/4) (3/4)

/-- geo.lattice.false-symmetric.witness. The closed rectangle between two rows. -/
theorem rectangle : Convex ℝ strip ∧ volume strip = 50 ∧
    ∀ x y : ℤ, ((x : ℝ),(y : ℝ)) ∉ strip := by
  refine ⟨(convex_Icc _ _).prod (convex_Icc _ _), ?_, ?_⟩
  · rw [strip, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
      ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  · intro x y h
    have low : (0 : ℝ) < y := lt_of_lt_of_le (by norm_num) h.2.1
    have high : (y : ℝ) < 1 := lt_of_le_of_lt h.2.2 (by norm_num)
    norm_cast at low high
    omega
end Arche.Lessons.LatticePoints.Refuted
