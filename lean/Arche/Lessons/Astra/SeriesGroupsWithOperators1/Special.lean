import Arche.Lessons.Astra.SeriesGroupsWithOperators1.Operators
import Arche.Lessons.Astra.SeriesGroupsWithOperators1.Shared

namespace Arche.Lessons.Astra.SeriesGroupsWithOperators1.Special

theorem certificate : (type_of% Operators.certificate) ∧ (type_of% Shared.modules) :=
  ⟨Operators.certificate,Shared.modules⟩

end Arche.Lessons.Astra.SeriesGroupsWithOperators1.Special
