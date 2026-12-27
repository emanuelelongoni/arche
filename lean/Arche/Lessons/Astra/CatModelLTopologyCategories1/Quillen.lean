import Arche.Lessons.Astra.CatModelLTopologyCategories1.Cells
import Arche.Lessons.Astra.CatModelLTopologyCategories1.Formulas
import Arche.Lessons.Astra.CatModelLTopologyCategories1.Inversion
import Arche.Lessons.Cells.Whitehead
import Mathlib.CategoryTheory.Localization.Equivalence

/-! The two comparisons in part (b) are quoted in the statement. -/
namespace Arche.Lessons.Astra.CatModelLTopologyCategories1.Quillen
open CategoryTheory CategoryTheory.Functor ContinuousMap Formulas Inversion
open Arche.Lessons.Cells.Whitehead
universe u

def W : MorphismProperty SSet.{u} := fun X Y f =>
  ∃ e : real.obj X ≃ₕ real.obj Y, e.toFun = (real.map f).hom

/-- In the counit square, cancel the right-hand weak equivalence, then apply
Whitehead to the two realisations. -/
theorem sing_preserves (counit : ∀ T : TopCat.{u}, Weak (adj.counit.app T))
    {T U : TopCat.{u}} (g : T ⟶ U) (hg : Weak g) : W (sing.map g) := by
  have h : Weak (real.map (sing.map g) ≫ adj.counit.app U) := by
    rw [show real.map (sing.map g) ≫ adj.counit.app U = adj.counit.app T ≫ g from
      adj.counit.naturality g]
    exact weak_comp (counit T) hg
  exact whitehead (weak_cancel h (counit U)) (Cells.cw (sing.obj T)) (Cells.cw (sing.obj U))

/-- The descended functors, with their comparison isomorphisms. -/
def Comparison : Prop :=
  ∃ E : W.{u}.Localization ≌ Weak.{u}.Localization,
    Nonempty (W.Q ⋙ E.functor ≅ real ⋙ Weak.Q) ∧
    Nonempty (Weak.Q ⋙ E.inverse ≅ sing ⋙ W.Q)

/-- cat.model.quillen-equivalence.proof. Part (a) holds unconditionally.
For (c) use precisely the two comparisons quoted in (b). -/
theorem certificate : UnitCounit.{u} ∧
    ((∀ T : TopCat.{u}, Weak (adj.counit.app T)) →
     (∀ X : SSet.{u}, W (adj.unit.app X)) → Comparison.{u}) := by
  refine ⟨formulas, fun hc hu => ?_⟩
  have hF : W.{u}.IsInvertedBy (real ⋙ Weak.Q) :=
    fun _ _ f hf => isIso_of_homotopyEquiv (real.map f) hf
  have hG : Weak.{u}.IsInvertedBy (sing ⋙ W.Q) :=
    fun _ _ g hg => Localization.inverts W.Q W _ (sing_preserves hc g hg)
  let F := Localization.lift _ hF W.Q
  let G := Localization.lift _ hG Weak.Q
  let a : W.Q ⋙ F ≅ real ⋙ Weak.Q := Localization.fac _ hF _
  let b : Weak.Q ⋙ G ≅ sing ⋙ W.Q := Localization.fac _ hG _
  have : IsIso (whiskerRight (adj.{u}).unit W.Q) := by
    rw [NatTrans.isIso_iff_isIso_app]
    exact fun X => Localization.inverts W.Q W _ (hu X)
  have : IsIso (whiskerRight (adj.{u}).counit Weak.Q) := by
    rw [NatTrans.isIso_iff_isIso_app]
    exact fun T => Localization.inverts Weak.Q Weak _ (hc T)
  let α : (real ⋙ Weak.Q) ⋙ G ≅ W.Q :=
    Functor.associator _ _ _ ≪≫ isoWhiskerLeft real b ≪≫
      (Functor.associator _ _ _).symm ≪≫
      (asIso (whiskerRight adj.unit W.Q)).symm ≪≫ Functor.leftUnitor _
  let β : (sing ⋙ W.Q) ⋙ F ≅ Weak.Q :=
    Functor.associator _ _ _ ≪≫ isoWhiskerLeft sing a ≪≫
      (Functor.associator _ _ _).symm ≪≫
      asIso (whiskerRight adj.counit Weak.Q) ≪≫ Functor.leftUnitor _
  exact ⟨Localization.equivalence W.Q W Weak.Q Weak _ F _ G α β, ⟨a⟩, ⟨b⟩⟩

end Arche.Lessons.Astra.CatModelLTopologyCategories1.Quillen
