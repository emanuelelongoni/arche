import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAnaNearNestedNowhereToMeet1.Shared
open Filter Topology Set

noncomputable def spanI := Icc (-1/2 : ℝ) (1/2)
noncomputable def width (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)
noncomputable def ramp (s t x : ℝ) : ℝ := min 1 (max 0 ((x-s)/(t-s)))
noncomputable def evening (n : ℕ) := ramp 0 (width n)
noncomputable def step (x : ℝ) : ℝ := if x ≤ 0 then 0 else 1
lemma pos (n : ℕ) : 0 < width n := by unfold width; positivity
lemma tend : Tendsto width atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
lemma bounds (s t x : ℝ) : 0 ≤ ramp s t x ∧ ramp s t x ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
lemma cont (s t : ℝ) : Continuous (ramp s t) := by unfold ramp; fun_prop
lemma left (n : ℕ) {x : ℝ} (h : x ≤ 0) : evening n x = 0 := by
  simp only [evening,ramp,sub_zero,max_eq_left (div_nonpos_of_nonpos_of_nonneg h (pos n).le),min_eq_right zero_le_one]
lemma right (n : ℕ) {x : ℝ} (h : width n ≤ x) : evening n x = 1 := by
  simp only [evening,ramp,sub_zero]
  exact min_eq_left (le_trans ((one_le_div (pos n)).mpr h) (le_max_right _ _))
end Arche.Lessons.Astra.ClaimsDevAnaNearNestedNowhereToMeet1.Shared
