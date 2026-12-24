import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.LinearAlgebra.Trace
import Arche.Lessons.Monoidal.Duals

/-!
# The trace of an endomorphism

`ExactPairing X Y` says that `Y` is a left dual of `X`, as in the certificate for dual objects.
Compositions are written from left to right.
-/

namespace Arche.Lessons.Monoidal.Traces

open CategoryTheory MonoidalCategory TensorProduct

universe v u

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The trace of `f : X ⟶ X` for the left dual `X'` of `X`: the composition
`ev ∘ c ∘ (f ⊗ 1) ∘ coev`. -/
def tr [SymmetricCategory C] (X X' : C) [ExactPairing X X'] (f : X ⟶ X) : 𝟙_ C ⟶ 𝟙_ C :=
  η_ X X' ≫ f ▷ X' ≫ (β_ X X').hom ≫ ε_ X X'

/-- Step 1. The transposed arrow `f^* : Y' ⟶ X'` of `f : X ⟶ Y`. -/
def transpose {X X' Y Y' : C} [ExactPairing X X'] [ExactPairing Y Y'] (f : X ⟶ Y) : Y' ⟶ X' :=
  (ρ_ Y').inv ≫ Y' ◁ η_ X X' ≫ Y' ◁ f ▷ X' ≫ (α_ Y' Y X').inv ≫ ε_ Y Y' ▷ X' ≫ (λ_ X').hom

variable {X X' Y Y' : C} [ExactPairing X X'] [ExactPairing Y Y']

/-- Step 1. An arrow slides through the coevaluation. -/
theorem slide_coev (f : X ⟶ Y) :
    η_ X X' ≫ f ▷ X' = η_ Y Y' ≫ Y ◁ transpose (X' := X') (Y' := Y') f := by
  symm
  calc η_ Y Y' ≫ Y ◁ transpose (X' := X') (Y' := Y') f
      = 𝟙 _ ⊗≫ (η_ Y Y' ▷ 𝟙_ C ≫ (Y ⊗ Y') ◁ (η_ X X' ≫ f ▷ X')) ⊗≫ Y ◁ ε_ Y Y' ▷ X' ⊗≫ 𝟙 _ := by
        unfold transpose; monoidal
    _ = (η_ X X' ≫ f ▷ X') ⊗≫ (η_ Y Y' ▷ Y ≫ (α_ Y Y' Y).hom ≫ Y ◁ ε_ Y Y') ▷ X' ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = η_ X X' ≫ f ▷ X' := by rw [ExactPairing.evaluation_coevaluation]; monoidal

/-- Step 1. An arrow slides through the evaluation. -/
theorem slide_ev (f : X ⟶ Y) :
    transpose (X' := X') (Y' := Y') f ▷ X ≫ ε_ X X' = Y' ◁ f ≫ ε_ Y Y' := by
  calc transpose (X' := X') (Y' := Y') f ▷ X ≫ ε_ X X'
      = 𝟙 _ ⊗≫ Y' ◁ η_ X X' ▷ X ⊗≫
          (((Y' ◁ f ≫ ε_ Y Y') ▷ (X' ⊗ X)) ≫ 𝟙_ C ◁ ε_ X X') ⊗≫ 𝟙 _ := by
        unfold transpose; monoidal
    _ = 𝟙 _ ⊗≫ Y' ◁ (η_ X X' ▷ X ≫ (α_ X X' X).hom ≫ X ◁ ε_ X X') ⊗≫ Y' ◁ f ≫ ε_ Y Y' := by
        rw [← whisker_exchange]; monoidal
    _ = Y' ◁ f ≫ ε_ Y Y' := by rw [ExactPairing.evaluation_coevaluation]; monoidal

/-- Step 2, part (b). The trace of a product does not depend on the order. The arrow `f ≫ g` is
`g ∘ f`. -/
theorem partB [SymmetricCategory C] (f : X ⟶ Y) (g : Y ⟶ X) :
    tr X X' (f ≫ g) = tr Y Y' (g ≫ f) := by
  calc tr X X' (f ≫ g)
      = (η_ X X' ≫ f ▷ X') ≫ g ▷ X' ≫ (β_ X X').hom ≫ ε_ X X' := by
        simp only [tr, comp_whiskerRight, Category.assoc]
    _ = η_ Y Y' ≫ (Y ◁ transpose (X' := X') (Y' := Y') f ≫ g ▷ X') ≫ (β_ X X').hom ≫ ε_ X X' := by
        rw [slide_coev (Y' := Y')]; simp only [Category.assoc]
    _ = η_ Y Y' ≫ g ▷ Y' ≫ (X ◁ transpose (X' := X') (Y' := Y') f ≫ (β_ X X').hom) ≫
          ε_ X X' := by
        rw [whisker_exchange]; simp only [Category.assoc]
    _ = η_ Y Y' ≫ g ▷ Y' ≫ (β_ X Y').hom ≫ transpose (X' := X') (Y' := Y') f ▷ X ≫ ε_ X X' := by
        rw [BraidedCategory.braiding_naturality_right]; simp only [Category.assoc]
    _ = η_ Y Y' ≫ g ▷ Y' ≫ ((β_ X Y').hom ≫ Y' ◁ f) ≫ ε_ Y Y' := by
        rw [slide_ev]; simp only [Category.assoc]
    _ = η_ Y Y' ≫ g ▷ Y' ≫ (f ▷ Y' ≫ (β_ Y Y').hom) ≫ ε_ Y Y' := by
        rw [BraidedCategory.braiding_naturality_left]
    _ = tr Y Y' (g ≫ f) := by simp only [tr, comp_whiskerRight, Category.assoc]

omit [ExactPairing Y Y'] in
/-- Step 3, part (a). The trace does not depend on the left dual. -/
theorem partA [SymmetricCategory C] (X'' : C) [ExactPairing X X''] (f : X ⟶ X) :
    tr X X'' f = tr X X' f := by
  obtain ⟨φ, hev, -, -, hcoev⟩ := Duals.partA X X' X''
  calc tr X X'' f = η_ X X' ≫ (X ◁ φ ≫ f ▷ X'') ≫ (β_ X X'').hom ≫ ε_ X X'' := by
        rw [tr, ← hcoev]; simp only [Category.assoc]
    _ = η_ X X' ≫ f ▷ X' ≫ (X ◁ φ ≫ (β_ X X'').hom) ≫ ε_ X X'' := by
        rw [whisker_exchange]; simp only [Category.assoc]
    _ = η_ X X' ≫ f ▷ X' ≫ (β_ X X').hom ≫ φ ▷ X ≫ ε_ X X'' := by
        rw [BraidedCategory.braiding_naturality_right]; simp only [Category.assoc]
    _ = tr X X' f := by rw [hev, tr]

end General

section VectorSpaces

variable {k : Type u} [Field k]

/-- Step 4. The trace for the left dual that belongs to a basis. -/
theorem trace_basis {V : ModuleCat.{u} k} {ι : Type*} [Fintype ι] (e : Module.Basis ι k V)
    (f : V ⟶ V) :
    letI := Duals.basisDual e
    (tr V (ModuleCat.of k (Module.Dual k V)) f).hom (1 : k) = ∑ i, e.coord i (f.hom (e i)) := by
  change (TensorProduct.lift LinearMap.id) ((TensorProduct.comm k V (Module.Dual k V))
    ((TensorProduct.map f.hom LinearMap.id) ((1 : k) • ∑ i, e i ⊗ₜ[k] e.coord i))) = _
  simp only [one_smul, map_sum, TensorProduct.map_tmul, TensorProduct.comm_tmul,
    TensorProduct.lift.tmul, LinearMap.id_apply]

/-- Part (c). For every left dual and every basis the trace is the sum of the diagonal entries of
the matrix. -/
theorem partC (V V' : ModuleCat.{u} k) [ExactPairing V V'] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Module.Basis ι k V) (f : V ⟶ V) :
    (tr V V' f).hom (1 : k) = ∑ i, LinearMap.toMatrix e e f.hom i i := by
  let _ := Duals.basisDual e
  rw [partA (X' := ModuleCat.of k (Module.Dual k V)), trace_basis e f]
  simp only [LinearMap.toMatrix_apply, Module.Basis.coord_apply]

/-- The dimension of a vector space with `n` basis vectors is `n · 1`. -/
theorem dimension (V V' : ModuleCat.{u} k) [ExactPairing V V'] :
    (tr V V' (𝟙 V)).hom (1 : k) = (Module.finrank k V : k) := by
  have : FiniteDimensional k V := (Duals.partC V).1 ⟨V', ⟨inferInstance⟩⟩
  rw [partC V V' (Module.finBasis k V)]
  simp

end VectorSpaces

/-- **cat.monoidal.traces.proof**, all parts. (a) The trace does not depend on the left dual.
(b) `tr (g ∘ f) = tr (f ∘ g)`. (c) For vector spaces it is the sum of the diagonal entries of a
matrix, for every basis and every left dual; the dimension is `n · 1`. -/
theorem traces :
    (∀ {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] (X X' X'' : C)
      [ExactPairing X X'] [ExactPairing X X''] (f : X ⟶ X), tr X X'' f = tr X X' f) ∧
    (∀ {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] (X X' Y Y' : C)
      [ExactPairing X X'] [ExactPairing Y Y'] (f : X ⟶ Y) (g : Y ⟶ X),
      tr X X' (f ≫ g) = tr Y Y' (g ≫ f)) ∧
    (∀ {k : Type u} [Field k] (V V' : ModuleCat.{u} k) [ExactPairing V V'],
      (∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (e : Module.Basis ι k V) (f : V ⟶ V),
        (tr V V' f).hom (1 : k) = ∑ i, LinearMap.toMatrix e e f.hom i i) ∧
      (tr V V' (𝟙 V)).hom (1 : k) = (Module.finrank k V : k)) :=
  ⟨fun _ _ X'' _ _ f => partA X'' f, fun _ _ _ _ _ _ f g => partB f g,
    fun V V' _ => ⟨fun e f => partC V V' e f, dimension V V'⟩⟩

end Arche.Lessons.Monoidal.Traces
