import Arche.Lessons.Astra.ProbFamilies4.Discrete
import Arche.Lessons.Astra.ProbFamilies4.Normal
import Arche.Lessons.Astra.ProbFamilies4.Waiting
import Arche.Lessons.Astra.ProbFamilies4.Uniform

namespace Arche.Lessons.Astra.ProbFamilies4.Common

/-- The four one-parameter examples, the full Gaussian family and the obstruction
from varying supports. Each component includes its density relative to the stated base. -/
theorem common_laws :
    (Discrete.Coin ∧ Discrete.Poisson) ∧
    (Normal.UnitVariance ∧ Normal.Domain ∧ Normal.GeneralVariance) ∧
    Waiting.Law ∧ Uniform.Exclusion :=
  ⟨Discrete.discrete, Normal.normal, Waiting.waiting, Uniform.exponential⟩

end Arche.Lessons.Astra.ProbFamilies4.Common

