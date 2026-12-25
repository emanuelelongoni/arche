import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.CategoryTheory.Opposites
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

set_option autoImplicit false

namespace Arche.Developments.ComputerMisses.Claim4

/-!
Certificate for the claim `m4` of `dev.cat.adjunction.equivalence.what-a-computer-misses`, stated at "For the tables
the mirror shows nothing new". In Lean `f ≫ g` is the prose `g ∘ f`: first `f` and then `g`. `FGModuleCat ℝ` is the
category of the real vector spaces of finite dimension with the linear maps, in any universe.
-/

open CategoryTheory Opposite

universe u

/-- The objects of `𝓜`: the numbers `0, 1, 2, …`. -/
structure Num where
  /-- The object as a number. -/
  n : ℕ

/-- `𝓜`: an arrow from `n` to `m` is a real table with `m` rows and `n` columns, and to do one after another is to
multiply. -/
instance : Category Num where
  Hom X Y := Matrix (Fin Y.n) (Fin X.n) ℝ
  id _ := 1
  comp A B := B * A
  id_comp A := Matrix.mul_one A
  comp_id A := Matrix.one_mul A
  assoc A B C := (Matrix.mul_assoc C B A).symm

/-- An arrow, read as a table. -/
def table {X Y : Num} (A : X ⟶ Y) : Matrix (Fin Y.n) (Fin X.n) ℝ := A

/-- Exchange the rows and the columns: an arrow from `X` to `Y` becomes one from `Y` to `X`. -/
def turned {X Y : Num} (A : X ⟶ Y) : Y ⟶ X := (table A).transpose

/-- Transposition, a functor from `𝓜` to its mirror image. -/
def transposition : Num ⥤ Numᵒᵖ where
  obj X := op X
  map A := (turned A).op
  map_id _ := congrArg Quiver.Hom.op Matrix.transpose_one
  map_comp A B := congrArg Quiver.Hom.op (Matrix.transpose_mul (table B) (table A))

theorem transposition_bijective (X Y : Num) :
    Function.Bijective (fun A : X ⟶ Y => transposition.map A) := by
  refine ⟨fun A B h => ?_, fun B => ⟨turned B.unop, ?_⟩⟩
  · exact Matrix.transpose_injective (congrArg Quiver.Hom.unop h)
  · exact congrArg Quiver.Hom.op (Matrix.transpose_transpose (table B.unop))

theorem transposition_isEquivalence : transposition.IsEquivalence where
  faithful := ⟨fun h => (transposition_bijective _ _).1 h⟩
  full := ⟨fun B => (transposition_bijective _ _).2 B⟩
  essSurj := ⟨fun X => ⟨X.unop, ⟨Iso.refl X⟩⟩⟩

/-- The space `ℝⁿ`, copied into the universe `u`. -/
abbrev Space (n : ℕ) : Type u := ULift.{u} (Fin n → ℝ)

/-- The linear map that a table describes. -/
def linear {X Y : Num} : (X ⟶ Y) ≃ (Space.{u} X.n →ₗ[ℝ] Space.{u} Y.n) :=
  (Matrix.toLin' (R := ℝ) (m := Fin Y.n) (n := Fin X.n)).toEquiv.trans
    (LinearEquiv.arrowCongr ULift.moduleEquiv.symm ULift.moduleEquiv.symm).toEquiv

/-- The functor `F : 𝓜 → 𝓥`. -/
def F : Num ⥤ FGModuleCat.{u} ℝ where
  obj X := FGModuleCat.of ℝ (Space.{u} X.n)
  map A := FGModuleCat.ofHom (linear A)
  map_id X := by
    refine FGModuleCat.hom_ext (LinearMap.ext fun x => ULift.ext ?_)
    exact Matrix.one_mulVec x.down
  map_comp A B := by
    refine FGModuleCat.hom_ext (LinearMap.ext fun x => ULift.ext ?_)
    exact (Matrix.mulVec_mulVec x.down (table B) (table A)).symm

theorem F_isEquivalence : F.{u}.IsEquivalence where
  faithful := ⟨fun {X Y _ _} h => linear.injective
    (congrArg (fun k : F.obj X ⟶ F.obj Y => k.hom.hom) h)⟩
  full := ⟨fun k => ⟨linear.symm k.hom.hom, FGModuleCat.hom_ext (linear.apply_symm_apply _)⟩⟩
  essSurj := ⟨fun V => ⟨⟨Module.finrank ℝ V⟩,
    ⟨((ULift.moduleEquiv (R := ℝ)).trans (Module.finBasis ℝ V).equivFun.symm).toFGModuleCatIso⟩⟩⟩

/-- Claim `m4`. Transposition is a functor from `𝓜` to `𝓜ᵒᵖ`. It leaves the objects as they are, exchanges the rows
and the columns of a table, and is bijective on the arrows. So `𝓜` is equivalent to `𝓜ᵒᵖ`. As `𝓜` is equivalent to
the category of real vector spaces of finite dimension, by the functor `F` of the text, this one is equivalent to
its opposite too. -/
theorem certificate :
    (∀ X : Num, transposition.obj X = op X) ∧
    (∀ (X Y : Num) (A : X ⟶ Y), table (transposition.map A).unop = (table A).transpose) ∧
    (∀ X Y : Num, Function.Bijective (fun A : X ⟶ Y => transposition.map A)) ∧
    transposition.IsEquivalence ∧ Nonempty (Num ≌ Numᵒᵖ) ∧
    F.{u}.IsEquivalence ∧ Nonempty (FGModuleCat.{u} ℝ ≌ (FGModuleCat.{u} ℝ)ᵒᵖ) := by
  have := transposition_isEquivalence
  have := F_isEquivalence.{u}
  refine ⟨fun _ => rfl, fun _ _ _ => rfl, transposition_bijective, inferInstance,
    ⟨transposition.asEquivalence⟩, inferInstance, ⟨?_⟩⟩
  exact F.asEquivalence.symm.trans (transposition.asEquivalence.trans F.asEquivalence.op)

end Arche.Developments.ComputerMisses.Claim4
