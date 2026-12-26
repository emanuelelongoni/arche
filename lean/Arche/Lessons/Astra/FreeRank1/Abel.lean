import Mathlib

namespace Arche.Lessons.Astra.FreeRank1.Abel

noncomputable section

/-- The multiplicative model of the free abelian group is defined as
the commutator quotient of the free group. The equivalence converts
from this model to the additive one, with generators corresponding. -/
def identify (X : Type*) :
    Additive (Group.Abelianization (FreeGroup X)) ≃+ FreeAddCommGroup X :=
  FreeAddCommGroup.freeAddCommGroupEquivAdditive.symm

lemma identify_generator {X : Type*} (x : X) :
    identify X (Additive.ofMul (Group.Abelianization.of (FreeGroup.of x))) =
      FreeAddCommGroup.of x := by
  rfl

theorem certificate {X Y : Type*} (e : FreeGroup X ≃* FreeGroup Y) : Nonempty (X ≃ Y) := by
  let ab : Group.Abelianization (FreeGroup X) ≃* Group.Abelianization (FreeGroup Y) :=
    e.abelianizationCongr
  let t := (identify X).symm.trans ((MulEquiv.toAdditive ab).trans (identify Y))
  let b := (FreeAddCommGroup.basis X).map t.toIntLinearEquiv
  exact ⟨b.indexEquiv (FreeAddCommGroup.basis Y)⟩

end


end Arche.Lessons.Astra.FreeRank1.Abel
