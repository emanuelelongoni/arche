import Arche.Lessons.Astra.ClaimsDevAnaGridFrontsNothingLeftToAverage2.Look

namespace Arche.Lessons.Astra.ClaimsDevAnaGridFrontsNothingLeftToAverage2.Slopes
open Arche.Lessons.Astra.ClaimsDevAnaGridFrontsNothingLeftToAverage2.Look

theorem certificate :
    slope 1 1 0.6 = 0 ∧ slope 1 0.6 0.5 = -0.1 ∧ slope 0.6 0.5 0 = -0.1 := by
  norm_num [slope, abs_of_neg]

end Arche.Lessons.Astra.ClaimsDevAnaGridFrontsNothingLeftToAverage2.Slopes
