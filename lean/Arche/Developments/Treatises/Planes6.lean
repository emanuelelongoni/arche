import Arche.Developments.Treatises.Planes5
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
Certificates for the treatise "Elimination and rank" (`planes`), last part: the determinant and the
volume of the block. `parallelepiped ℝ A.row` is the block whose edges are the rows of `A`.
-/

set_option autoImplicit false

namespace Arche.Developments.Treatises.Planes6
open Matrix MeasureTheory

/-- The volume of the block with the rows of `A` as edges is the determinant without its sign. -/
theorem volume_block {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    volume (parallelepiped ℝ A.row) = ENNReal.ofReal |A.det| := by
  have h := Measure.addHaar_parallelepiped (Pi.basisFun ℝ n) A.row
  rw [Module.Basis.addHaar_def, Module.Basis.parallelepiped_basisFun, addHaarMeasure_eq_volume_pi,
    Pi.basisFun_det_apply] at h
  exact h

/-- "The move slides one face of the block along itself. ... *the volume stays*", and the block of
the page has the volume `7`. -/
theorem volume_stays :
    (∀ {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n ℝ), Planes5.Slide A B →
      volume (parallelepiped ℝ A.row) = volume (parallelepiped ℝ B.row)) ∧
    volume (parallelepiped ℝ Planes5.block.row) = 7 := by
  refine ⟨fun A B h => ?_, ?_⟩
  · rw [volume_block, volume_block, Planes5.keep (.single h)]
  · rw [volume_block, Planes5.seven.2]
    norm_num

end Arche.Developments.Treatises.Planes6
