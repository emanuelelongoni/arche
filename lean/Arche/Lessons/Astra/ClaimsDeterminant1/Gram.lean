import Arche.Lessons.Exterior.CauchyBinet

namespace Arche.Lessons.Astra.ClaimsDeterminant1.Gram
open Arche.Lessons.Exterior.CauchyBinet Matrix MeasureTheory Set Module
open scoped Classical RealInnerProductSpace
noncomputable section

variable {m n : ℕ}
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev plane (v : Fin m → Space n) := Submodule.span ℝ (Set.range v)

def inPlane (v : Fin m → Space n) (i : Fin m) : plane v :=
  ⟨v i, Submodule.subset_span (Set.mem_range_self i)⟩

/-- Intrinsic Lebesgue volume in the spanned m-plane, zero in lower dimension. -/
def boxVolume (v : Fin m → Space n) : ℝ :=
  if LinearIndependent ℝ v then volume.real (parallelepiped ℝ (inPlane v)) else 0

lemma volume_sq (v : Fin m → Space n) :
    boxVolume v ^ 2 = (Matrix.gram ℝ v).det := by
  unfold boxVolume
  split
  next h =>
    have rank : finrank ℝ (plane v) = m := by rw [plane, finrank_span_eq_card h, Fintype.card_fin]
    let b : OrthonormalBasis (Fin m) ℝ (plane v) :=
      (stdOrthonormalBasis ℝ (plane v)).reindex (finCongr rank)
    have eq : Matrix.gram ℝ v = Matrix.gram ℝ (inPlane v) := rfl
    rw [measureReal_def, ← b.addHaar_eq_volume, Measure.addHaar_parallelepiped,
      ENNReal.toReal_ofReal (abs_nonneg _), sq_abs, eq,
      Matrix.gram_eq_conjTranspose_mul b, det_mul, det_conjTranspose, star_trivial, sq,
      Module.Basis.det_apply]
    rfl
  next h =>
    rw [zero_pow (by decide)]
    exact (not_ne_iff.mp (fun ne => h (Matrix.linearIndependent_of_det_gram_ne_zero ne))).symm

def rows (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) : Space n := WithLp.toLp 2 (A i)

theorem certificate (A : Matrix (Fin m) (Fin n) ℝ) :
    boxVolume (rows A) ^ 2 = (Matrix.gram ℝ (rows A)).det ∧
    (Matrix.gram ℝ (rows A)).det =
      ∑ s : Sets m n, (A.submatrix id (idx s)).det ^ 2 := by
  refine ⟨volume_sq _, ?_⟩
  have eq : Matrix.gram ℝ (rows A) = A * Aᵀ := by
    ext i j
    simp [gram_apply, rows, PiLp.inner_apply, Matrix.mul_apply, mul_comm]
  rw [eq, expansion, minors]
  apply Finset.sum_congr rfl
  intro s _
  rw [show Aᵀ.submatrix (idx s) id = (A.submatrix id (idx s))ᵀ from rfl, det_transpose, sq]

end
end Arche.Lessons.Astra.ClaimsDeterminant1.Gram
