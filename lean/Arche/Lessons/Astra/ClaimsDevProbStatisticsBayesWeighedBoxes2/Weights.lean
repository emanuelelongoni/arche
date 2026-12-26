import Mathlib


namespace Arche.Lessons.Astra.ClaimsDevProbStatisticsBayesWeighedBoxes2.Weights

noncomputable section

def weight (a total : ℝ) := a / total

theorem three_coins :
    let a : ℝ := 1/3 * 0^2
    let b : ℝ := 1/3 * (1/2)^2
    let c : ℝ := 1/3 * 1^2
    let z := a+b+c
    z = 5/12 ∧ weight a z = 0 ∧ weight b z = 1/5 ∧ weight c z = 4/5 := by
  norm_num [weight]

def A (n : ℕ) : ℝ := 1/10 * (3/5)^n
def B (n : ℕ) : ℝ := 9/10 * (1/5)^n
def post (n : ℕ) := weight (A n) (A n + B n)

theorem odds :
    (∀ n, A n / B n = 1/9 * 3^n) ∧ post 1 = 1/4 ∧ post 2 = 1/2 ∧ post 3 = 3/4 := by
  refine ⟨?_, by norm_num [post, A, B, weight]⟩
  intro n
  unfold A B
  rw [div_pow, div_pow, one_pow]
  field_simp
  <;> ring

end

end Arche.Lessons.Astra.ClaimsDevProbStatisticsBayesWeighedBoxes2.Weights
