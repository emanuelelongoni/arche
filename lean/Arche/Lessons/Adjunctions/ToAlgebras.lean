import Mathlib

open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace Arche.Lessons.Adjunctions.ToAlgebras

variable {C D : Type*} [Category* C] [Category* D]
    {F : C ⥤ D} {G : D ⥤ C} (a : F ⊣ G)

/-- cat.adjunction.to-algebras.proof: the counit action and its naturality. -/
def comparison : D ⥤ a.toMonad.Algebra where
  obj B := {
    A := G.obj B
    a := G.map (a.counit.app B)
    unit := a.right_triangle_components B
    assoc := by
      have n := a.counit_naturality (a.counit.app B)
      dsimp at n ⊢
      erw [← G.map_comp, ← n, G.map_comp]
      rfl }
  map h := {
    f := G.map h
    h := by
      have n := a.counit_naturality h
      dsimp at n ⊢
      erw [← G.map_comp, n, G.map_comp]
      rfl }

/-- cat.adjunction.to-algebras.proof: both triangles commute strictly. -/
theorem triangles :
    comparison a ⋙ a.toMonad.forget = G ∧ F ⋙ comparison a = a.toMonad.free :=
  ⟨rfl, rfl⟩

/-- cat.adjunction.to-algebras.proof: if the original action is an algebra
map to a competing action, precomposition with Tη forces equality. -/
theorem force {T : CategoryTheory.Monad C} (X Y Z : T.Algebra)
    (source : X = T.free.obj Z.A) (target : Y.A = Z.A)
    (h : X ⟶ Y)
    (under : h.f = eqToHom (congrArg CategoryTheory.Monad.Algebra.A source) ≫
      Z.a ≫ eqToHom target.symm) : Y = Z := by
  subst X
  obtain ⟨B, k, ku, ka⟩ := Y
  change B = Z.A at target
  subst B
  have he : h.f = Z.a := by
    simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using under
  have compat := h.h
  rw [he] at compat
  change T.map Z.a ≫ k = T.μ.app Z.A ≫ Z.a at compat
  have eq := congrArg (fun p => T.map (T.η.app Z.A) ≫ p) compat
  erw [← Category.assoc, ← CategoryTheory.Functor.map_comp, Z.unit,
    CategoryTheory.Functor.map_id, Category.id_comp, ← Category.assoc,
    T.right_unit, Category.id_comp] at eq
  subst k
  rfl

/-- cat.adjunction.to-algebras.proof: apply the forcing argument to Kε,
then compare maps after forgetting. -/
theorem unique (K : D ⥤ a.toMonad.Algebra)
    (u : K ⋙ a.toMonad.forget = G) (v : F ⋙ K = a.toMonad.free) :
    K = comparison a := by
  have objects (B : D) : K.obj B = (comparison a).obj B := by
    apply force _ _ _ (CategoryTheory.Functor.congr_obj v (G.obj B))
      (CategoryTheory.Functor.congr_obj u B) (K.map (a.counit.app B))
    exact CategoryTheory.Functor.congr_hom u (a.counit.app B)
  refine CategoryTheory.Functor.ext objects ?_
  intro B B' h
  apply a.toMonad.forget.map_injective
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
    eqToHom_map, eqToHom_map]
  exact CategoryTheory.Functor.congr_hom u h

/-- cat.adjunction.to-algebras.proof: existence and strict uniqueness. -/
theorem existsUnique :
    ∃! K : D ⥤ a.toMonad.Algebra,
      K ⋙ a.toMonad.forget = G ∧ F ⋙ K = a.toMonad.free :=
  ⟨comparison a, triangles a, fun K h => unique a K h.1 h.2⟩
end Arche.Lessons.Adjunctions.ToAlgebras
