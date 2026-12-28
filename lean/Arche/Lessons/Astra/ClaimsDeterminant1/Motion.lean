import Mathlib
namespace Arche.Lessons.Astra.ClaimsDeterminant1.Motion

theorem kicks {R : Type*} [CommRing R] (x v : Fin 2 → R) (c : R) :
    Matrix.det (Matrix.of ![x+v,v+c • (x+v)]) = Matrix.det (Matrix.of ![x,v]) := by
  rw [Matrix.det_fin_two, Matrix.det_fin_two]
  simp
  ring

end Arche.Lessons.Astra.ClaimsDeterminant1.Motion
