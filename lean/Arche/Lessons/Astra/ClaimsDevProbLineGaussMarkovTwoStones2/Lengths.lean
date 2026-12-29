import Arche.Lessons.Astra.ClaimsDevProbLineGaussMarkovTwoStones2.Shared

open MeasureTheory ProbabilityTheory Arche.Lessons.Astra.ClaimsDevProbLineGaussMarkovTwoStones2.Shared
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevProbLineGaussMarkovTwoStones2.Lengths

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {v : ℝ}

theorem variances_of_sums {Y : Fin 4 → Ω → ℝ} (H : Model P v Y) :
    Var[estimate Y ![1/4,1/4,1/4,1/4]; P] = (1/4)*v ∧
    Var[estimate Y ![1,-1,0,0]; P] = 2*v ∧
    Var[estimate Y ![1/3,1/3,1/3,-1]; P] = (4/3)*v ∧
    Var[estimate Y ![1,1,-1,0]; P] = 3*v := by
  norm_num [H.var,Fin.sum_univ_succ]


theorem which_are_uncorrelated {Y : Fin 3 → Ω → ℝ} (H : Model P v Y) :
    cov[estimate Y ![1,1,0],estimate Y ![1,-1,0]; P] = 0 ∧
    cov[estimate Y ![1,0,0],estimate Y ![1,1,0]; P] ≠ 0 ∧
    cov[estimate Y ![1/3,1/3,1/3],estimate Y ![2/3,-1/3,-1/3]; P] = 0 ∧
    cov[estimate Y ![1,-1,0],estimate Y ![1,1,-2]; P] = 0 := by
  norm_num [H.cov,Fin.sum_univ_three,H.pos.ne']

end Arche.Lessons.Astra.ClaimsDevProbLineGaussMarkovTwoStones2.Lengths
