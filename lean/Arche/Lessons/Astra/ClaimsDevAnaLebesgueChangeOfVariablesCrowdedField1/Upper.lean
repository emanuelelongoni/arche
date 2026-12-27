import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaLebesgueChangeOfVariablesCrowdedField1.Upper
open UpperHalfPlane MeasureTheory
open scoped MatrixGroups NNReal
noncomputable section

/-- Lebesgue area on the open upper half-plane, with density 1/y². -/
def area : Measure ℍ :=
  (volume.comap UpperHalfPlane.coe).withDensity fun z =>
    ↑((1 / NNReal.mk z.im z.im_pos.le : ℝ≥0) ^ 2)

def dilation : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![2,0;0,1] (by norm_num [Matrix.det_fin_two])

def inversion : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![0,-1;1,0] (by norm_num [Matrix.det_fin_two])

def double (z : ℍ) : ℍ := dilation • z
def invert (z : ℍ) : ℍ := inversion • z

lemma double_coe (z : ℍ) : (double z : ℂ) = 2 * (z : ℂ) := by
  have hd : 0 < dilation.det.val := by
    norm_num [dilation, Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.det_fin_two]
  rw [double,coe_smul_of_det_pos hd]
  simp [dilation, num, denom, Matrix.GeneralLinearGroup.mkOfDetNeZero]

lemma invert_coe (z : ℍ) : (invert z : ℂ) = -1 / (z : ℂ) := by
  have hi : 0 < inversion.det.val := by
    norm_num [inversion, Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.det_fin_two]
  rw [invert,coe_smul_of_det_pos hi]
  simp [inversion, num, denom, Matrix.GeneralLinearGroup.mkOfDetNeZero]

theorem certificate :
    (∀ z : ℍ, (double z : ℂ) = 2 * (z : ℂ)) ∧
    (∀ z : ℍ, (invert z : ℂ) = -1 / (z : ℂ)) ∧
    MeasurePreserving double area area ∧ MeasurePreserving invert area area := by
  rw [show area = volume from UpperHalfPlane.volume_def.symm]
  exact ⟨double_coe, invert_coe, measurePreserving_smul dilation volume,
    measurePreserving_smul inversion volume⟩

end
end Arche.Lessons.Astra.ClaimsDevAnaLebesgueChangeOfVariablesCrowdedField1.Upper
