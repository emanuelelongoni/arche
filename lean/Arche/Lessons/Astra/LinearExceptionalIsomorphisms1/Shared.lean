import Arche.Lessons.Astra.LinearPslSimple1.Orders
import Arche.Lessons.SmallSimple.OneSixtyEight

noncomputable section
namespace Arche.Lessons.Astra.LinearExceptionalIsomorphisms1.Shared
open Matrix Arche.Lessons.Astra.LinearPslSimple1 Arche.Lessons.SmallSimple.OneSixtyEight
open scoped MatrixGroups

lemma three : Nat.card PSL(3,ZMod 2) = 168 ∧ IsSimpleGroup PSL(3,ZMod 2) :=
  Orders.tabulated (by rw [Nat.card_zmod]; decide)

def gl3 : GL (Fin 3) (ZMod 2) ≃* PSL(3,ZMod 2) := by
  let i := (SpecialLinearGroup.toGL : SL(3,ZMod 2) →* GL (Fin 3) (ZMod 2))
  have b : Function.Bijective i := by
    refine ⟨SpecialLinearGroup.toGL_injective,fun A => ?_⟩
    have h : Nat.card (ZMod 2)ˣ = 1 := by rw [Nat.card_units,Nat.card_zmod]
    have := (Nat.card_eq_one_iff_unique.mp h).1
    have e : GeneralLinearGroup.det A = 1 := Subsingleton.elim _ _
    exact ⟨⟨A.val,congrArg Units.val e⟩,Units.ext rfl⟩
  let e := MulEquiv.ofBijective i b
  refine e.symm.trans (MulEquiv.ofBijective (QuotientGroup.mk' _) ?_)
  apply (Nat.bijective_iff_surjective_and_card _).mpr
  exact ⟨QuotientGroup.mk'_surjective _,(Nat.card_congr e.toEquiv).trans
    (card_GL3.trans three.1.symm)⟩

lemma simple3 : IsSimpleGroup (GL (Fin 3) (ZMod 2)) := gl3.isSimpleGroup_congr.mpr three.2

end Arche.Lessons.Astra.LinearExceptionalIsomorphisms1.Shared
