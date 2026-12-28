import Arche.Lessons.LatticePaths.HankelPaths

namespace Arche.Lessons.Astra.ClaimsDeterminant1.Arches

/-- The unshifted case of the disjoint-path proof of the Catalan Hankel determinants. -/
theorem certificate (n : ℕ) (hn : 1 ≤ n) :
    (Matrix.of fun i j : Fin n =>
      ((2 * ((i : ℕ) + j)).choose (i + j) / ((i + j : ℕ) + 1) : ℚ)).det = 1 :=
  (Arche.Lessons.LatticePaths.HankelPaths.hankel n hn).1

end Arche.Lessons.Astra.ClaimsDeterminant1.Arches
