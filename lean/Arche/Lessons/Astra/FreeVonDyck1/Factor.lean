import Arche.Lessons.Astra.FreeVonDyck1.Shared

namespace Arche.Lessons.Astra.FreeVonDyck1.Factor
open Arche.Lessons.GroupProofs.FreePresentations2.Shared Shared
variable {X H : Type*} [Group H]

theorem certificate (R : Set (Word X)) (φ : X → H) : VonDyck R φ := by
  apply finish
  let π := PresentedGroup.mk (FreeGroup.mk '' R)
  let F := FreeGroup.lift φ
  constructor
  · rintro ⟨f,h⟩ r hr
    have unique : f.comp π = F := by
      ext x
      rw [MonoidHom.comp_apply]
      exact (h x).trans FreeGroup.lift_apply_of.symm
    rw [val_eq_lift]
    change F _ = _
    rw [← unique,MonoidHom.comp_apply]
    unfold π
    rw [mk_eq_bar,bar_relator hr,map_one]
  · intro rel
    have ker : Subgroup.normalClosure (FreeGroup.mk '' R) ≤ F.ker := by
      apply Subgroup.normalClosure_le_normal
      rintro _ ⟨r,hr,rfl⟩
      exact MonoidHom.mem_ker.mpr ((val_eq_lift φ r).symm.trans (rel r hr))
    refine ⟨QuotientGroup.lift _ F ker,fun x => ?_⟩
    exact FreeGroup.lift_apply_of

end Arche.Lessons.Astra.FreeVonDyck1.Factor
