import Mathlib
open CategoryTheory CategoryTheory.Limits Opposite
noncomputable section
universe u v w t
namespace Arche.Lessons.Adjunctions.DensityTheorem
variable {C : Type u} [SmallCategory C] (P : Cᵒᵖ ⥤ Type u)

abbrev diagram := (Functor.Elements.π P).leftOp ⋙ yoneda

def hats : Cocone (diagram P) where
  pt := P
  ι :=
    { app j := yonedaEquiv.symm j.unop.val
      naturality := by
        intro i j f
        dsimp [diagram]
        rw [Category.comp_id, yonedaEquiv_symm_naturality_left]
        exact congrArg yonedaEquiv.symm f.unop.map_val }

/-- cat.adjunction.density.proof. Evaluate each leg at the identity. -/
def density : IsColimit (hats P) where
  desc s :=
    { app X := ↾fun x => yonedaEquiv (s.ι.app (op (P.elementsMk X x)))
      naturality := by
        intro X Y f
        ext x
        have h := s.w (Quiver.Hom.op (Functor.Elements.homMk (x := P.elementsMk X x)
          (y := P.elementsMk Y (P.map f x)) f rfl))
        dsimp [diagram, hats] at h ⊢
        exact (congrArg yonedaEquiv h.symm).trans
          (yonedaEquiv_naturality' (s.ι.app (op (P.elementsMk X x))) f).symm }
  fac s j := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp]
    change yonedaEquiv (s.ι.app (op (P.elementsMk _ (yonedaEquiv
      (yonedaEquiv.symm j.unop.val))))) = _
    rw [Equiv.apply_symm_apply]
  uniq s m hm := by
    ext X x
    have h := congrArg yonedaEquiv (hm (op (P.elementsMk X x)))
    rw [yonedaEquiv_comp] at h
    change m.app X (yonedaEquiv (yonedaEquiv.symm x)) = _ at h
    rw [Equiv.apply_symm_apply] at h
    exact h
