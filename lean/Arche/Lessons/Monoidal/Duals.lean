import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.Tactic

/-!
# Dual objects

`ExactPairing X Y` is the statement of the atom that `Y` is a left dual `X^*` of `X`: it has
`η_ X Y : 𝟙_ C ⟶ X ⊗ Y` (coev) and `ε_ X Y : Y ⊗ X ⟶ 𝟙_ C` (ev) with the two triangle identities.
Compositions are written from left to right.
-/

namespace Arche.Lessons.Monoidal.Duals

open CategoryTheory MonoidalCategory TensorProduct

universe v u

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Step 1. The arrow `φ = (ev ⊗ 1)(1 ⊗ coev')` from one left dual of `X` to another. -/
def compare (X Y Y' : C) [ExactPairing X Y] [ExactPairing X Y'] : Y ⟶ Y' :=
  (ρ_ Y).inv ≫ Y ◁ η_ X Y' ≫ (α_ Y X Y').inv ≫ ε_ X Y ▷ Y' ≫ (λ_ Y').hom

variable {X Y Y' : C} [ExactPairing X Y] [ExactPairing X Y']

/-- Step 1. An arrow that is compatible with the evaluations is `compare`. -/
theorem eq_compare (φ : Y ⟶ Y') (h : φ ▷ X ≫ ε_ X Y' = ε_ X Y) : φ = compare X Y Y' := by
  calc φ = φ ≫ (ρ_ Y').inv ≫ (Y' ◁ η_ X Y' ≫ (α_ Y' X Y').inv ≫ ε_ X Y' ▷ Y') ≫ (λ_ Y').hom := by
        rw [ExactPairing.coevaluation_evaluation]; simp
    _ = (ρ_ Y).inv ≫ (φ ▷ 𝟙_ C ≫ Y' ◁ η_ X Y') ≫ (α_ Y' X Y').inv ≫ ε_ X Y' ▷ Y' ≫ (λ_ Y').hom := by
        monoidal
    _ = (ρ_ Y).inv ≫ Y ◁ η_ X Y' ≫ (α_ Y X Y').inv ≫ (φ ▷ X ≫ ε_ X Y') ▷ Y' ≫ (λ_ Y').hom := by
        rw [← whisker_exchange]; monoidal
    _ = compare X Y Y' := by rw [h]; rfl

/-- Step 1. The arrow `compare` is compatible with the evaluations. -/
theorem compare_ev : compare X Y Y' ▷ X ≫ ε_ X Y' = ε_ X Y := by
  calc compare X Y Y' ▷ X ≫ ε_ X Y'
      = (ρ_ Y).inv ▷ X ≫ (Y ◁ η_ X Y') ▷ X ≫ (α_ Y X Y').inv ▷ X ≫ (α_ (Y ⊗ X) Y' X).hom ≫
          (ε_ X Y ▷ (Y' ⊗ X) ≫ 𝟙_ C ◁ ε_ X Y') ≫ (λ_ (𝟙_ C)).hom := by
        unfold compare; monoidal
    _ = 𝟙 _ ⊗≫ Y ◁ (η_ X Y' ▷ X ≫ (α_ X Y' X).hom ≫ X ◁ ε_ X Y') ⊗≫ ε_ X Y := by
        rw [← whisker_exchange]; monoidal
    _ = ε_ X Y := by rw [ExactPairing.evaluation_coevaluation]; monoidal

omit [ExactPairing X Y'] in
/-- Step 2. The comparison of a left dual with itself is the identity. -/
theorem compare_self : compare X Y Y = 𝟙 Y := (eq_compare (𝟙 Y) (by simp)).symm

/-- Step 2. The two comparisons are inverse to each other, by the uniqueness in step 1. -/
theorem compare_comp : compare X Y Y' ≫ compare X Y' Y = 𝟙 Y := by
  rw [← compare_self (X := X)]
  apply eq_compare
  rw [comp_whiskerRight, Category.assoc, compare_ev, compare_ev]

/-- Step 2. The comparison is compatible with the coevaluations. -/
theorem coev_compare : η_ X Y ≫ X ◁ compare X Y Y' = η_ X Y' := by
  calc η_ X Y ≫ X ◁ compare X Y Y'
      = 𝟙 _ ⊗≫ (η_ X Y ▷ 𝟙_ C ≫ (X ⊗ Y) ◁ η_ X Y') ⊗≫ X ◁ (ε_ X Y ▷ Y') ⊗≫ 𝟙 _ := by
        unfold compare; monoidal
    _ = η_ X Y' ⊗≫ (η_ X Y ▷ X ≫ (α_ X Y X).hom ≫ X ◁ ε_ X Y) ▷ Y' ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = η_ X Y' := by rw [ExactPairing.evaluation_coevaluation]; monoidal

/-- Part (a). There is exactly one arrow between two left duals that is compatible with the
evaluations. It is an isomorphism and compatible with the coevaluations. -/
theorem partA (X Y Y' : C) [ExactPairing X Y] [ExactPairing X Y'] :
    ∃ φ : Y ⟶ Y', φ ▷ X ≫ ε_ X Y' = ε_ X Y ∧
      (∀ ψ : Y ⟶ Y', ψ ▷ X ≫ ε_ X Y' = ε_ X Y → ψ = φ) ∧
      IsIso φ ∧ η_ X Y ≫ X ◁ φ = η_ X Y' :=
  ⟨compare X Y Y', compare_ev, eq_compare, ⟨compare X Y' Y, compare_comp, compare_comp⟩,
    coev_compare⟩

omit [ExactPairing X Y'] in
/-- Step 3. If one begins with `f`, the way there and back gives `f`. -/
theorem there_and_back {A Z : C} (f : Y ⊗ A ⟶ Z) :
    Y ◁ ((λ_ A).inv ≫ η_ X Y ▷ A ≫ (α_ X Y A).hom ≫ X ◁ f) ≫ (α_ Y X Z).inv ≫ ε_ X Y ▷ Z ≫
      (λ_ Z).hom = f := by
  calc _ = 𝟙 _ ⊗≫ Y ◁ η_ X Y ▷ A ⊗≫ ((Y ⊗ X) ◁ f ≫ ε_ X Y ▷ Z) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (Y ◁ η_ X Y ≫ (α_ Y X Y).inv ≫ ε_ X Y ▷ Y) ▷ A ⊗≫ f := by
        rw [whisker_exchange]; monoidal
    _ = f := by rw [ExactPairing.coevaluation_evaluation]; monoidal

omit [ExactPairing X Y'] in
/-- Step 3. If one begins with `g`, the way back and there gives `g`. -/
theorem back_and_there {A Z : C} (g : A ⟶ X ⊗ Z) :
    (λ_ A).inv ≫ η_ X Y ▷ A ≫ (α_ X Y A).hom ≫
      X ◁ (Y ◁ g ≫ (α_ Y X Z).inv ≫ ε_ X Y ▷ Z ≫ (λ_ Z).hom) = g := by
  calc _ = 𝟙 _ ⊗≫ (η_ X Y ▷ A ≫ (X ⊗ Y) ◁ g) ⊗≫ X ◁ ε_ X Y ▷ Z ⊗≫ 𝟙 _ := by monoidal
    _ = g ⊗≫ (η_ X Y ▷ X ≫ (α_ X Y X).hom ≫ X ◁ ε_ X Y) ▷ Z ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = g := by rw [ExactPairing.evaluation_coevaluation]; monoidal

/-- Part (b). The map `f ↦ (1_X ⊗ f)(coev ⊗ 1)` is a bijection. -/
theorem partB (X Y A Z : C) [ExactPairing X Y] :
    Function.Bijective fun f : Y ⊗ A ⟶ Z =>
      (λ_ A).inv ≫ η_ X Y ▷ A ≫ (α_ X Y A).hom ≫ X ◁ f :=
  Function.bijective_iff_has_inverse.2
    ⟨fun g => Y ◁ g ≫ (α_ Y X Z).inv ≫ ε_ X Y ▷ Z ≫ (λ_ Z).hom, there_and_back, back_and_there⟩

end General

section VectorSpaces

variable {k : Type u} [Field k]

/-- Step 4. The left dual of a vector space with a finite basis: the space of linear forms with
`ev (ξ ⊗ v) = ξ v` and `coev 1 = ∑ e_i ⊗ e_i^*`. -/
@[reducible] noncomputable def basisDual {V : ModuleCat.{u} k} {ι : Type*} [Fintype ι]
    (e : Module.Basis ι k V) : ExactPairing V (ModuleCat.of k (Module.Dual k V)) where
  coevaluation' := ModuleCat.ofHom
    (LinearMap.toSpanSingleton k (V ⊗[k] Module.Dual k V) (∑ i, e i ⊗ₜ[k] e.coord i))
  evaluation' := ModuleCat.ofHom (TensorProduct.lift LinearMap.id)
  coevaluation_evaluation' := by
    ext : 1
    apply TensorProduct.ext'
    intro ξ c
    change (TensorProduct.map (TensorProduct.lift LinearMap.id) LinearMap.id)
      ((TensorProduct.assoc k _ _ _).symm (ξ ⊗ₜ[k] (c • ∑ i, e i ⊗ₜ[k] e.coord i))) =
      (1 : k) ⊗ₜ[k] (c • ξ)
    have h : ξ = ∑ i, ξ (e i) • e.coord i := by
      apply e.ext
      intro j
      simp
    simp only [TensorProduct.tmul_smul, map_smul, TensorProduct.tmul_sum, map_sum,
      TensorProduct.assoc_symm_tmul, TensorProduct.map_tmul, TensorProduct.lift.tmul,
      LinearMap.id_apply]
    conv_rhs => rw [h]
    rw [TensorProduct.tmul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← TensorProduct.smul_tmul, smul_eq_mul, mul_one]
  evaluation_coevaluation' := by
    ext : 1
    apply TensorProduct.ext'
    intro c v
    change (TensorProduct.map LinearMap.id (TensorProduct.lift LinearMap.id))
      ((TensorProduct.assoc k _ _ _) ((c • ∑ i, e i ⊗ₜ[k] e.coord i) ⊗ₜ[k] v)) =
      (c • v) ⊗ₜ[k] (1 : k)
    have h : v = ∑ i, e.coord i v • e i := (e.sum_repr v).symm
    simp only [← TensorProduct.smul_tmul', map_smul, TensorProduct.sum_tmul, map_sum,
      TensorProduct.assoc_tmul, TensorProduct.map_tmul, TensorProduct.lift.tmul,
      LinearMap.id_apply]
    conv_rhs => rw [h]
    rw [TensorProduct.sum_tmul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [TensorProduct.smul_tmul, smul_eq_mul, mul_one]

/-- Step 4. The first triangle identity says `v = ∑ ev (ξ_i ⊗ v) v_i`, if
`coev 1 = ∑ v_i ⊗ ξ_i`. -/
theorem triangle_formula {V W : ModuleCat.{u} k} [ExactPairing V W] {ι : Type*} (s : Finset ι)
    (x : ι → V) (ξ : ι → W) (h : (η_ V W).hom (1 : k) = ∑ i ∈ s, x i ⊗ₜ[k] ξ i) (v : V) :
    v = ∑ i ∈ s, ((ε_ V W).hom (ξ i ⊗ₜ[k] v) : k) • x i := by
  have t := congrArg (fun f => (TensorProduct.rid k V) (f.hom ((1 : k) ⊗ₜ[k] v)))
    (ExactPairing.evaluation_coevaluation V W)
  change (TensorProduct.rid k V) ((TensorProduct.map LinearMap.id (ε_ V W).hom)
    ((TensorProduct.assoc k V W V) ((η_ V W).hom (1 : k) ⊗ₜ[k] v))) =
    (TensorProduct.rid k V) (((1 : k) • v) ⊗ₜ[k] (1 : k)) at t
  rw [h] at t
  simp only [TensorProduct.sum_tmul, map_sum] at t
  rw [TensorProduct.rid_tmul, one_smul, one_smul] at t
  exact t.symm

/-- Part (c). A vector space has a left dual exactly if its dimension is finite. -/
theorem partC (V : ModuleCat.{u} k) :
    (∃ W : ModuleCat.{u} k, Nonempty (ExactPairing V W)) ↔ FiniteDimensional k V := by
  constructor
  · rintro ⟨W, ⟨p⟩⟩
    obtain ⟨s, hs⟩ := TensorProduct.exists_finset ((η_ V W).hom (1 : k) : V ⊗[k] W)
    classical
    refine ⟨⟨s.image Prod.fst, eq_top_iff.2 fun v _ => ?_⟩⟩
    rw [triangle_formula s Prod.fst Prod.snd hs v]
    exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _
      (Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hi)))
  · intro _
    exact ⟨_, ⟨basisDual (Module.finBasis k V)⟩⟩

end VectorSpaces

/-- **cat.monoidal.duals.proof**, all parts. (a) Two left duals are isomorphic by exactly one
arrow that is compatible with the evaluations, and it is compatible with the coevaluations.
(b) The transposition is a bijection. (c) The vector spaces with a left dual are those of finite
dimension. -/
theorem duals :
    (∀ {C : Type u} [Category.{v} C] [MonoidalCategory C] (X Y Y' : C) [ExactPairing X Y]
      [ExactPairing X Y'], ∃ φ : Y ⟶ Y', φ ▷ X ≫ ε_ X Y' = ε_ X Y ∧
        (∀ ψ : Y ⟶ Y', ψ ▷ X ≫ ε_ X Y' = ε_ X Y → ψ = φ) ∧
        IsIso φ ∧ η_ X Y ≫ X ◁ φ = η_ X Y') ∧
    (∀ {C : Type u} [Category.{v} C] [MonoidalCategory C] (X Y A Z : C) [ExactPairing X Y],
      Function.Bijective fun f : Y ⊗ A ⟶ Z =>
        (λ_ A).inv ≫ η_ X Y ▷ A ≫ (α_ X Y A).hom ≫ X ◁ f) ∧
    (∀ {k : Type u} [Field k] (V : ModuleCat.{u} k),
      (∃ W : ModuleCat.{u} k, Nonempty (ExactPairing V W)) ↔ FiniteDimensional k V) :=
  ⟨fun X Y Y' => partA X Y Y', fun X Y A Z => partB X Y A Z, partC⟩

end Arche.Lessons.Monoidal.Duals
