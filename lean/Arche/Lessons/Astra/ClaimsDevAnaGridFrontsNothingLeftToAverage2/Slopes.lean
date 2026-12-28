import Arche.Lessons.Astra.ClaimsDevAnaGridFrontsNothingLeftToAverage2.Look

namespace Arche.Lessons.Astra.ClaimsDevAnaGridFrontsNothingLeftToAverage2.Slopes

theorem certificate :
    Look.slope 1 1 0.6 = 0 ∧ Look.slope 1 0.6 0.5 = -0.1 ∧ Look.slope 0.6 0.5 0 = -0.1 := by
  norm_num [Look.slope, abs_of_neg]

end Arche.Lessons.Astra.ClaimsDevAnaGridFrontsNothingLeftToAverage2.Slopes
