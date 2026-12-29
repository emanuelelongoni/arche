import Arche.Lessons.Astra.ClaimsDevProbLineGaussMarkovTwoStones2.Shared

open MeasureTheory ProbabilityTheory Arche.Lessons.Astra.ClaimsDevProbLineGaussMarkovTwoStones2.Shared
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevProbLineGaussMarkovTwoStones2.Shortest

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {v : ℝ}

def target : Fin 3 → ℝ := ![2/3,1/3,-1/3]

theorem find_the_shortest_list (Y : ℝ → ℝ → Fin 3 → Ω → ℝ)
    (H : ∀ b c, Model P v (Y b c))
    (hm : ∀ b c i, P[Y b c i] = ![b,b+c,c] i) :
    (∀ b c, P[estimate (Y b c) target] = b ∧
      Var[estimate (Y b c) target; P] = (2/3)*v) ∧
    ∀ a : Fin 3 → ℝ, (∀ b c, P[estimate (Y b c) a] = b) →
      a 0 + a 1 = 1 ∧ a 1 + a 2 = 0 ∧
      (∀ b c, Var[estimate (Y b c) a; P] = (1-2*a 1 + 3*(a 1)^2)*v) ∧
      (a ≠ target → ∀ b c, (2/3)*v < Var[estimate (Y b c) a; P]) := by
  constructor
  · intro b c
    rw [(H b c).mean, (H b c).var]
    norm_num [target, Fin.sum_univ_three, hm]
    ring
  intro a ha
  have h₁ := ha 1 0
  have h₂ := ha 0 1
  rw [(H 1 0).mean] at h₁
  rw [(H 0 1).mean] at h₂
  norm_num [Fin.sum_univ_three, hm] at h₁ h₂
  have eq (b c : ℝ) : Var[estimate (Y b c) a; P] = (1-2*a 1 + 3*(a 1)^2)*v := by
    rw [(H _ _).var, Fin.sum_univ_three, show a 0 = 1-a 1 by linarith,
      show a 2 = -a 1 by linarith]
    ring
  refine ⟨h₁,h₂,eq,?_⟩
  intro ne b c
  rw [eq]
  have h : a 1 ≠ 1/3 := by
    intro e
    apply ne
    ext i
    fin_cases i <;> norm_num [target] <;> linarith
  apply mul_lt_mul_of_pos_right _ (H b c).pos
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr h)]

end Arche.Lessons.Astra.ClaimsDevProbLineGaussMarkovTwoStones2.Shortest
