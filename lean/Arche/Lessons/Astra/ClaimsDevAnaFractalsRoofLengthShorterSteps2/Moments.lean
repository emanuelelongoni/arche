import Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps2.Shared

/-! Sparse large values keep the first absolute moment bounded. A uniform
fourth-moment bound changes the conclusion. Finite laws use nonnegative
real masses, with no equal-weight assumption. -/

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps2.Moments

open Filter Topology Finset

/-- The pointwise inequality is y(y + 6b)(y − 3b)² ≥ 0 for y = |x|
and b = √(A / 3). The mass normalization is not needed in this step. -/
lemma squeeze {ι : Type*} (S : Finset ι) (w X : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) {A : ℝ} (ha : 0 < A)
    (h2 : ∑ i ∈ S, w i * X i ^ 2 = A)
    (h4 : ∑ i ∈ S, w i * X i ^ 4 ≤ 3 * A^2) :
    Real.sqrt (A/3) ≤ ∑ i ∈ S, w i * |X i| := by
  let b := Real.sqrt (A/3)
  have bp : 0 < b := by unfold b; positivity
  have eb : A = 3*b^2 := by rw [Real.sq_sqrt (by positivity : 0 ≤ A/3)]; ring
  have point (x : ℝ) : 9*A * x^2 ≤ x^4 + 18*A*b * |x| := by
    have q : |x|^4 = x^4 := by rw [show 4 = 2*2 by rfl, pow_mul, sq_abs, pow_mul]
    rw [eb, ← q, ← sq_abs x]
    nlinarith only [show 0 ≤ |x| * (|x| + 6*b) * (|x| - 3*b)^2 by positivity]
  have both : 9*A * (∑ i ∈ S, w i * X i ^ 2) ≤
      (∑ i ∈ S, w i * X i ^ 4) + 18*A*b * (∑ i ∈ S, w i * |X i|) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    linarith only [mul_le_mul_of_nonneg_left (point (X i)) (hw i hi)]
  rw [h2] at both
  apply le_of_mul_le_mul_left _ (show 0 < 18*A*b by positivity)
  change 18*A*b*b ≤ _
  calc
    _ = 6*A^2 := by rw [eb]; ring
    _ ≤ _ := by linarith

def weight (m : ℕ) : Fin 3 → ℝ := ![1/(2*m), 1/(2*m), 1 - 1/m]
def value (m : ℕ) : Fin 3 → ℝ := ![(m:ℝ), -(m:ℝ), 0]

theorem example_law (m : ℕ) (hm : 1 ≤ m) :
    (∀ i, 0 ≤ weight m i) ∧ (∑ i, weight m i) = 1 ∧
    (∑ i, weight m i * value m i ^ 2) = m ∧
    (∑ i, weight m i * |value m i|) = 1 ∧
    (∑ i, weight m i * value m i ^ 4) = (m:ℝ)^3 := by
  have ge : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have pos : 0 < (m : ℝ) := lt_of_lt_of_le zero_lt_one ge
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · change 0 ≤ 1 / (2 * (m:ℝ)); positivity
    · change 0 ≤ 1 / (2 * (m:ℝ)); positivity
    · change 0 ≤ 1 - 1 / (m:ℝ)
      rw [sub_nonneg, div_le_iff₀ pos, one_mul]
      exact ge
  all_goals
    simp [Fin.sum_univ_succ, weight, value, abs_of_pos pos]
    field_simp
    ring

lemma growth : Tendsto (fun m : ℕ => Real.sqrt ((m:ℝ)/3)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num))

/-- The example answers no. Under the additional assumption, every
finite law has a lower bound that tends to infinity with m. -/
theorem squares_and_sizes :
    (∀ m : ℕ, 1 ≤ m →
      (∀ i, 0 ≤ weight m i) ∧ (∑ i, weight m i) = 1 ∧
      (∑ i, weight m i * value m i ^ 2) = m ∧
      (∑ i, weight m i * |value m i|) = 1 ∧
      (∑ i, weight m i * value m i ^ 4) = (m:ℝ)^3) ∧
    ∀ B : ℝ, ∀ᶠ m : ℕ in atTop, ∀ (ι : Type*) (S : Finset ι) (w X : ι → ℝ),
      (∀ i ∈ S, 0 ≤ w i) → (∑ i ∈ S, w i) = 1 →
      (∑ i ∈ S, w i * X i ^ 2) = m → (∑ i ∈ S, w i * X i ^ 4) ≤ 3 * (m:ℝ)^2 →
      B < ∑ i ∈ S, w i * |X i| := by
  refine ⟨example_law, fun B => ?_⟩
  filter_upwards [growth.eventually (eventually_gt_atTop B),
    eventually_gt_atTop (0 : ℕ)] with m h hm
  intro ι S w X hw _ h2 h4
  exact h.trans_le (squeeze S w X hw (by exact_mod_cast hm : 0 < (m:ℝ)) h2 h4)

end Arche.Lessons.Astra.ClaimsDevAnaFractalsRoofLengthShorterSteps2.Moments
