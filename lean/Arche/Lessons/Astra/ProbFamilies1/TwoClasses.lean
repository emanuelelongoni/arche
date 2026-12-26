import Arche.Lessons.Astra.ProbFamilies1.Shared


namespace Arche.Lessons.Astra.ProbFamilies1.TwoClasses

open Shared Real MeasureTheory
noncomputable section

/-- Bayes weights for a binary parameter, with positive class weights w₁ and w₀. -/
def posterior (w₁ w₀ u v : ℝ) := w₁ * exp u / (w₁ * exp u + w₀ * exp v)

lemma odds {w₁ w₀ : ℝ} (h₁ : 0 < w₁) (h₀ : 0 < w₀) (u v : ℝ) :
    posterior w₁ w₀ u v = 1 / (1 + exp (-(log (w₁ / w₀) + u - v))) := by
  rw [posterior,exp_neg,exp_sub,exp_add,exp_log (by positivity)]
  field_simp

/-- Both posterior identities, independently of whether slopes are identifiable. -/
theorem identities {d : ℕ} (η₀ η₁ t : Fin d → ℝ) (A : (Fin d → ℝ) → ℝ)
    {q s₀ s₁ : ℝ} (hp : 0 < q) (hq : q < 1) (hs : 0 < s₀) (hr : 0 < s₁) :
    let a := log (q / (1 - q)) - A η₁ + A η₀
    let b := η₁ - η₀
    let u := η₁ ⬝ᵥ t - A η₁
    let v := η₀ ⬝ᵥ t - A η₀
    posterior q (1-q) u v = 1 / (1 + exp (-(a + b ⬝ᵥ t))) ∧
    posterior (q*s₁) ((1-q)*s₀) u v = 1 / (1 + exp (-(a + log (s₁/s₀) + b ⬝ᵥ t))) := by
  dsimp only
  have hn := sub_pos.mpr hq
  rw [odds hp hn, odds (mul_pos hp hr) (mul_pos hn hs), sub_dotProduct,
    mul_div_mul_comm, log_mul (by positivity) (by positivity)]
  constructor <;> congr 5 <;> ring

/-- One point, unit mass, constant zero statistic. Every parameter is admissible
and gives the same density. Even with η₀ fixed, η₁ − η₀ can be arbitrary. -/
theorem example_flat (η : Fin 1 → ℝ) :
    let μ := Measure.dirac ()
    let T := fun _ : Unit => (0 : Fin 1 → ℝ)
    η ∈ H μ T ∧ exp (η ⬝ᵥ T () - A μ T η) = 1 := by
  simp [H,weight,A,Z]

end

end Arche.Lessons.Astra.ProbFamilies1.TwoClasses
