import Arche.Lessons.Astra.LinearCentresAndProjectiveGroups1.Point
import Arche.Lessons.Astra.LinearCentresAndProjectiveGroups1.Shared

namespace Arche.Lessons.Astra.LinearCentresAndProjectiveGroups1.Lines

theorem certificate (F : Type*) [Field F] (n : ℕ) (hn : 1 ≤ n) : Shared.Result F n :=
  Shared.finish hn (fun h => Point.star h)

end Arche.Lessons.Astra.LinearCentresAndProjectiveGroups1.Lines
