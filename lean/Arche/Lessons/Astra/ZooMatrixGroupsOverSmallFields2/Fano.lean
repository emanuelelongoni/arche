import Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields2.Presentation
import Mathlib
namespace Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields2.Fano
open Relations Matrix
open Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields1.Seven
abbrev GL3 := GeneralLinearGroup (Fin 3) (ZMod 2)
noncomputable section
def X : GL3 := GeneralLinearGroup.mkOfDetNeZero !![0,0,1;1,0,1;0,1,0]
  (by rw [det_fin_three]; decide)
def Y : GL3 := GeneralLinearGroup.mkOfDetNeZero !![1,0,0;0,0,1;0,1,1]
  (by rw [det_fin_three]; decide)
def Z : GL3 := GeneralLinearGroup.mkOfDetNeZero !![1,0,0;0,0,1;0,1,0]
  (by rw [det_fin_three]; decide)

set_option maxHeartbeats 1000000 in
lemma matrix_laws : laws X Y Z := by
  unfold laws
  rw [mul_inv_eq_iff_eq_mul]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> apply Units.ext <;> decide +kernel

lemma nonidentity : X ≠ 1 := by
  intro h
  have e := congrArg (fun u : GL3 => u.val 0 0) h
  exact (by decide : (0 : ZMod 2) ≠ 1) e

end
end Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields2.Fano
