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

end Arche.Lessons.Astra.ClaimsDevProbLineGaussMarkovTwoStones2.Lengths
