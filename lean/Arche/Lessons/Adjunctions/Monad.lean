import Mathlib

open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace Arche.Lessons.Adjunctions.Monad

variable {C D : Type*} [Category* C] [Category* D]
    {F : C ⥤ D} {G : D ⥤ C} (a : F ⊣ G)

/-- cat.adjunction.monad.proof (a): map counit naturality, then use both triangles. -/
def induced : CategoryTheory.Monad C where
  toFunctor := F ⋙ G
  η := a.unit
  μ := Functor.whiskerRight (Functor.whiskerLeft F a.counit) G
  assoc X := by
    have n := a.counit_naturality (a.counit.app (F.obj X))
    dsimp at n ⊢
    rw [← G.map_comp, n, G.map_comp]
  right_unit X := by
    dsimp
    rw [← G.map_comp, a.left_triangle_components, G.map_id]
  left_unit X := a.right_triangle_components _

variable (T : CategoryTheory.Monad C)

/-- cat.adjunction.monad.proof (b): the free action and map. -/
def free : C ⥤ T.Algebra where
  obj X := {
    A := T.obj X
    a := T.μ.app X
    unit := T.left_unit X
    assoc := (T.assoc X).symm }
  map f := { f := T.map f, h := T.μ.naturality f }

/-- cat.adjunction.monad.proof: any extension is forced by its restriction. -/
theorem forced (X : C) (B : T.Algebra) (h : (free T).obj X ⟶ B) :
    T.map (T.η.app X ≫ h.f) ≫ B.a = h.f := by
  erw [CategoryTheory.Functor.map_comp, Category.assoc, h.h]
  change T.map (T.η.app X) ≫ T.μ.app X ≫ h.f = _
  erw [← Category.assoc, T.right_unit, Category.id_comp]

/-- cat.adjunction.monad.proof: the forced extension respects evaluation. -/
def extend (X : C) (B : T.Algebra) (f : X ⟶ B.A) : (free T).obj X ⟶ B where
  f := T.map f ≫ B.a
  h := by
    change T.map (T.map f ≫ B.a) ≫ B.a = T.μ.app X ≫ T.map f ≫ B.a
    rw [Functor.map_comp, Category.assoc, ← B.assoc, ← Category.assoc,
      T.mu_naturality, Category.assoc]

/-- cat.adjunction.monad.proof: restriction and extension are inverse. -/
def adj : free T ⊣ T.forget :=
  Adjunction.mkOfHomEquiv {
    homEquiv := fun X B => {
      toFun := fun h => T.η.app X ≫ h.f
      invFun := extend T X B
      left_inv := fun h => CategoryTheory.Monad.Algebra.Hom.ext (forced T X B h)
      right_inv := by
        intro f
        change T.η.app X ≫ T.map f ≫ B.a = f
        erw [← Category.assoc, ← T.unit_naturality, Category.assoc, B.unit, Category.comp_id] }
    homEquiv_naturality_left_symm := by
      intro X' X B f g
      apply CategoryTheory.Monad.Algebra.Hom.ext
      change T.map (f ≫ g) ≫ B.a = T.map f ≫ T.map g ≫ B.a
      rw [Functor.map_comp, Category.assoc]
    homEquiv_naturality_right := by
      intro X B B' h k
      exact (Category.assoc _ _ _).symm }

/-- cat.adjunction.monad.proof, step 3: recover the underlying functor, unit,
counit action and multiplication componentwise. -/
theorem recovery :
    free T ⋙ T.forget = T.toFunctor ∧
    (∀ X, (adj T).unit.app X = T.η.app X) ∧
    (∀ B, ((adj T).counit.app B).f = B.a) ∧
    ∀ X, (adj T).toMonad.μ.app X = T.μ.app X := by
  have counit (B : T.Algebra) : ((adj T).counit.app B).f = B.a := by
    change T.map (𝟙 B.A) ≫ B.a = B.a
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
  exact ⟨rfl, fun X => Category.comp_id (T.η.app X), counit,
    fun X => counit ((free T).obj X)⟩
end Arche.Lessons.Adjunctions.Monad
