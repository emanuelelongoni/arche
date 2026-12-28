import Mathlib
import Arche.Lessons.Next.N10Helly.CompactHull

namespace Arche.Lessons.Astra.ClaimsDevAnaDerivSignUnderYourFeet1.Hull

theorem compact (s : Set (EuclideanSpace ℝ (Fin 2))) (hs : IsCompact s) :
    IsCompact (convexHull ℝ s) :=
  Arche.Lessons.Next.N10Helly.CompactHull.hull_compact hs

end Arche.Lessons.Astra.ClaimsDevAnaDerivSignUnderYourFeet1.Hull
