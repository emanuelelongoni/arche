import Mathlib

namespace Arche.Lessons.Astra.AnaPiecesComputation2.Shared
noncomputable section

abbrev E := EuclideanSpace ℝ (Fin 2)
def p (x y : ℝ) : E := !₂[x,y]
def tri (h d : ℝ) := convexHull ℝ ({p (-h) 0, p h 0, p 0 d} : Set E)

end
end Arche.Lessons.Astra.AnaPiecesComputation2.Shared
