import Mathlib

namespace Arche.Lessons.SumsOfSquares.Identity

variable {R : Type*} [CommRing R]

private def M (n a b : R) : Matrix (Fin 2) (Fin 2) R :=
  !![a, -n*b; b, a]

private lemma determinant (n a b : R) : (M n a b).det = a^2+n*b^2 := by
  simp [M, Matrix.det_fin_two]
  ring

-- Step 1. Check all four entries.
private lemma product (n a b c d : R) :
    M n a b * M n c d = M n (a*c-n*b*d) (a*d+b*c) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

-- Step 2. Take determinants, then change the sign of b.
/-- nt.squares.brahmagupta.proof-determinants, both signs. -/
theorem brahmagupta (n a b c d : R) :
    (a^2+n*b^2)*(c^2+n*d^2) = (a*c-n*b*d)^2+n*(a*d+b*c)^2 ∧
    (a^2+n*b^2)*(c^2+n*d^2) = (a*c+n*b*d)^2+n*(a*d-b*c)^2 := by
  have first (t : R) :
      (a^2+n*t^2)*(c^2+n*d^2) = (a*c-n*t*d)^2+n*(a*d+t*c)^2 := by
    rw [← determinant, ← determinant, ← Matrix.det_mul, product, determinant]
  exact ⟨first b, by simpa [sub_eq_add_neg] using first (-b)⟩

end Arche.Lessons.SumsOfSquares.Identity
