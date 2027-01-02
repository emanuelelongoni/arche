import Arche.Lessons.SimplicialSets.Realisation
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.Topology.Category.TopCat.Basic

/-! The quotient realisation and the singular complex of `cat.simplicial.realisation`,
bundled as adjoint functors. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

open CategoryTheory Opposite
open scoped Simplicial
open Arche.Lessons.SimplicialSets.Realisation

namespace Arche.Lessons.Astra.CatModelLTopologyCategories1.Formulas

/-- Geometric realisation acts on representatives by changing the simplex. -/
def real : SSet.{u} ⥤ TopCat.{u} where
  obj X := TopCat.of (Space X)
  map f := TopCat.ofHom (realMap f)
  map_id X := by
    refine TopCat.ext fun p => ?_
    obtain ⟨⟨⟨n, x⟩, t⟩, rfl⟩ := Quot.exists_rep (p : Space X)
    rfl
  map_comp {X Y Z} f g := by
    refine TopCat.ext fun p => ?_
    obtain ⟨⟨⟨n, x⟩, t⟩, rfl⟩ := Quot.exists_rep (p : Space X)
    rfl

/-- Singular simplices are carried forward by composition. -/
def sing : TopCat.{u} ⥤ SSet.{u} where
  obj T := Sing T
  map g := singMap g.hom
  map_id _ := by ext n x; rfl
  map_comp _ _ := by ext n x; rfl

/-- Use the natural bijection obtained by descending compatible maps to the quotient. -/
def adj : real.{u} ⊣ sing.{u} :=
  Adjunction.mkOfHomEquiv {
    homEquiv := fun X T =>
      (TopCat.Hom.equivContinuousMap (real.obj X) T).trans (homEquiv X T)
    homEquiv_naturality_left_symm := by
      intro X' X T f g
      refine TopCat.ext fun p => ?_
      obtain ⟨⟨⟨n, x⟩, t⟩, rfl⟩ := Quot.exists_rep (p : Space X')
      rfl
    homEquiv_naturality_right := by
      intro X T T' f g
      ext n x
      rfl }

/-- Part (a) of `cat.model.quillen-equivalence`, on all representatives. -/
def UnitCounit : Prop :=
  (∀ (X : SSet.{u}) (n : ℕ) (x : X _⦋n⦌) (t : Simplex n),
    (val (T := Space X) (n := n) ((adj.unit.app X).app (op ⦋n⦌) x)).toFun t = pt x t) ∧
  ∀ (T : TopCat.{u}) (n : ℕ) (σ : (Sing T) _⦋n⦌) (t : Simplex n),
    adj.counit.app T (pt σ t) = val σ t

/-- In `mkOfHomEquiv` these are respectively the forward image of the identity on
the realisation and the inverse image of the identity on the singular complex.
Both formulas thus reduce to evaluation on the given representative. -/
theorem formulas : UnitCounit.{u} :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

end Arche.Lessons.Astra.CatModelLTopologyCategories1.Formulas
