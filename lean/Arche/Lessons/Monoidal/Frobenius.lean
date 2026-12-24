import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic

/-!
# Frobenius algebras

A monoid in a monoidal category is an object `A` with `MonObj A`, with the arrows `μ` and `η`.
Compositions are written from left to right.
-/

namespace Arche.Lessons.Monoidal.Frobenius

open CategoryTheory MonoidalCategory MonObj TensorProduct

universe v u

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : C} [MonObj A]

/-- Condition (1) for `γ`, with `β = ε ∘ μ`. -/
structure IsForm (ε : A ⟶ 𝟙_ C) (γ : 𝟙_ C ⟶ A ⊗ A) : Prop where
  left : (ρ_ A).inv ≫ A ◁ γ ≫ (α_ A A A).inv ≫ (μ ≫ ε) ▷ A ≫ (λ_ A).hom = 𝟙 A
  right : (λ_ A).inv ≫ γ ▷ A ≫ (α_ A A A).hom ≫ A ◁ (μ ≫ ε) ≫ (ρ_ A).hom = 𝟙 A

/-- Condition (2) for `δ`. -/
structure IsComul (ε : A ⟶ 𝟙_ C) (δ : A ⟶ A ⊗ A) : Prop where
  coassoc : δ ≫ δ ▷ A ≫ (α_ A A A).hom = δ ≫ A ◁ δ
  counit_left : δ ≫ ε ▷ A ≫ (λ_ A).hom = 𝟙 A
  counit_right : δ ≫ A ◁ ε ≫ (ρ_ A).hom = 𝟙 A
  frobenius_left : A ◁ δ ≫ (α_ A A A).inv ≫ μ ▷ A = μ ≫ δ
  frobenius_right : δ ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ = μ ≫ δ

/-- The arrow `(μ ⊗ 1)(1 ⊗ γ)`. -/
def bendRight (γ : 𝟙_ C ⟶ A ⊗ A) : A ⟶ A ⊗ A :=
  (ρ_ A).inv ≫ A ◁ γ ≫ (α_ A A A).inv ≫ μ ▷ A

/-- The arrow `(1 ⊗ μ)(γ ⊗ 1)`. -/
def bendLeft (γ : 𝟙_ C ⟶ A ⊗ A) : A ⟶ A ⊗ A :=
  (λ_ A).inv ≫ γ ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ

variable {ε : A ⟶ 𝟙_ C} {γ : 𝟙_ C ⟶ A ⊗ A}

/-- Step 1. The second formula is the first expression for `κ`. -/
theorem bendLeft_eq (h : IsForm ε γ) : bendLeft γ =
    𝟙 _ ⊗≫ γ ▷ A ⊗≫ ((A ⊗ A) ⊗ A) ◁ γ ⊗≫ A ◁ (μ[A] ▷ A ≫ μ[A] ≫ ε) ▷ A ⊗≫ 𝟙 _ := by
  calc bendLeft γ = bendLeft γ ≫
        A ◁ ((ρ_ A).inv ≫ A ◁ γ ≫ (α_ A A A).inv ≫ (μ ≫ ε) ▷ A ≫ (λ_ A).hom) := by
        rw [h.left]; simp
    _ = 𝟙 _ ⊗≫ γ ▷ A ⊗≫ A ◁ (μ[A] ▷ 𝟙_ C ≫ A ◁ γ) ⊗≫ A ◁ (μ[A] ≫ ε) ▷ A ⊗≫ 𝟙 _ := by
        unfold bendLeft; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- Step 1. The first formula is the second expression for `κ`. -/
theorem bendRight_eq (h : IsForm ε γ) : bendRight γ =
    𝟙 _ ⊗≫ γ ▷ A ⊗≫ ((A ⊗ A) ⊗ A) ◁ γ ⊗≫
      A ◁ ((α_ A A A).hom ≫ A ◁ μ[A] ≫ μ[A] ≫ ε) ▷ A ⊗≫ 𝟙 _ := by
  calc bendRight γ = bendRight γ ≫
        ((λ_ A).inv ≫ γ ▷ A ≫ (α_ A A A).hom ≫ A ◁ (μ ≫ ε) ≫ (ρ_ A).hom) ▷ A := by
        rw [h.right]; simp
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ bendRight γ ≫ γ ▷ (A ⊗ A)) ⊗≫ A ◁ (μ[A] ≫ ε) ▷ A ⊗≫ 𝟙 _ := by
        monoidal
    _ = _ := by rw [whisker_exchange]; unfold bendRight; monoidal

/-- Step 1. The two formulas give one arrow, since `β` is associative. -/
theorem bend_eq (h : IsForm ε γ) : bendRight γ = bendLeft γ := by
  rw [bendRight_eq h, bendLeft_eq h, MonObj.mul_assoc_assoc]

/-- Step 2. The first form of the compatibility with the multiplication. -/
theorem frobenius_bendRight (γ : 𝟙_ C ⟶ A ⊗ A) :
    A ◁ bendRight γ ≫ (α_ A A A).inv ≫ μ ▷ A = μ ≫ bendRight γ := by
  calc _ = 𝟙 _ ⊗≫ (A ⊗ A) ◁ γ ⊗≫ ((α_ A A A).hom ≫ A ◁ μ ≫ μ) ▷ A ⊗≫ 𝟙 _ := by
        unfold bendRight; monoidal
    _ = 𝟙 _ ⊗≫ ((A ⊗ A) ◁ γ ≫ μ ▷ (A ⊗ A)) ⊗≫ μ[A] ▷ A ⊗≫ 𝟙 _ := by
        rw [← MonObj.mul_assoc]; monoidal
    _ = _ := by rw [whisker_exchange]; unfold bendRight; monoidal

/-- Step 2. The second form of the compatibility with the multiplication. -/
theorem frobenius_bendLeft (γ : 𝟙_ C ⟶ A ⊗ A) :
    bendLeft γ ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ = μ ≫ bendLeft γ := by
  calc _ = 𝟙 _ ⊗≫ γ ▷ A ▷ A ⊗≫ A ◁ (μ[A] ▷ A ≫ μ[A]) ⊗≫ 𝟙 _ := by unfold bendLeft; monoidal
    _ = 𝟙 _ ⊗≫ (γ ▷ (A ⊗ A) ≫ (A ⊗ A) ◁ μ) ⊗≫ A ◁ μ[A] ⊗≫ 𝟙 _ := by
        rw [MonObj.mul_assoc]; monoidal
    _ = _ := by rw [← whisker_exchange]; unfold bendLeft; monoidal

/-- Step 2. From the form to the comultiplication. -/
theorem isComul (h : IsForm ε γ) : IsComul ε (bendRight γ) where
  frobenius_left := frobenius_bendRight γ
  frobenius_right := by rw [bend_eq h]; exact frobenius_bendLeft γ
  counit_left := by
    rw [← h.left]; simp only [bendRight, comp_whiskerRight, Category.assoc]
  counit_right := by
    rw [bend_eq h, ← h.right]
    simp only [bendLeft, whiskerLeft_comp, Category.assoc]
  coassoc := by
    have hr : bendRight γ ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ = μ ≫ bendRight γ := by
      rw [bend_eq h]; exact frobenius_bendLeft γ
    calc bendRight γ ≫ bendRight γ ▷ A ≫ (α_ A A A).hom
        = 𝟙 _ ⊗≫ A ◁ γ ⊗≫ (μ ≫ bendRight γ) ▷ A ⊗≫ 𝟙 _ := by
          nth_rewrite 1 [bendRight]; monoidal
      _ = 𝟙 _ ⊗≫ (A ◁ γ ≫ bendRight γ ▷ (A ⊗ A)) ⊗≫ A ◁ μ[A] ▷ A ⊗≫ 𝟙 _ := by
          rw [← hr]; monoidal
      _ = bendRight γ ≫ A ◁ ((ρ_ A).inv ≫ A ◁ γ ≫ (α_ A A A).inv ≫ μ ▷ A) := by
          rw [whisker_exchange]; monoidal
      _ = bendRight γ ≫ A ◁ bendRight γ := rfl

/-- Step 3. From the comultiplication to the form, with `γ = δ η`. -/
theorem isForm {δ : A ⟶ A ⊗ A} (h : IsComul ε δ) : IsForm ε (η ≫ δ) where
  left := by
    calc _ = (ρ_ A).inv ≫ A ◁ η ≫ (A ◁ δ ≫ (α_ A A A).inv ≫ μ ▷ A) ≫ ε ▷ A ≫ (λ_ A).hom := by
          simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
      _ = (ρ_ A).inv ≫ (A ◁ η ≫ μ) ≫ (δ ≫ ε ▷ A ≫ (λ_ A).hom) := by
          rw [h.frobenius_left]; simp only [Category.assoc]
      _ = 𝟙 A := by rw [h.counit_left, MonObj.mul_one]; simp
  right := by
    calc _ = (λ_ A).inv ≫ η ▷ A ≫ (δ ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ) ≫ A ◁ ε ≫ (ρ_ A).hom := by
          simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
      _ = (λ_ A).inv ≫ (η ▷ A ≫ μ) ≫ (δ ≫ A ◁ ε ≫ (ρ_ A).hom) := by
          rw [h.frobenius_right]; simp only [Category.assoc]
      _ = 𝟙 A := by rw [h.counit_right, MonObj.one_mul]; simp

/-- Step 4. The arrow `γ` is unique. -/
theorem form_unique {γ' : 𝟙_ C ⟶ A ⊗ A} (h : IsForm ε γ) (h' : IsForm ε γ') : γ' = γ := by
  calc γ' = γ' ≫ ((λ_ A).inv ≫ γ ▷ A ≫ (α_ A A A).hom ≫ A ◁ (μ ≫ ε) ≫ (ρ_ A).hom) ▷ A := by
        rw [h.right]; simp
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ γ' ≫ γ ▷ (A ⊗ A)) ⊗≫ A ◁ (μ[A] ≫ ε) ▷ A ⊗≫ 𝟙 _ := by monoidal
    _ = γ ≫ A ◁ ((ρ_ A).inv ≫ A ◁ γ' ≫ (α_ A A A).inv ≫ (μ ≫ ε) ▷ A ≫ (λ_ A).hom) := by
        rw [whisker_exchange]; monoidal
    _ = γ := by rw [h'.left]; simp

/-- Step 4. The comultiplication is determined by its value on the unit. -/
theorem comul_formula {δ : A ⟶ A ⊗ A} (h : IsComul ε δ) : δ = bendRight (η ≫ δ) := by
  symm
  calc bendRight (η ≫ δ) = (ρ_ A).inv ≫ A ◁ η ≫ (A ◁ δ ≫ (α_ A A A).inv ≫ μ ▷ A) := by
        simp only [bendRight, whiskerLeft_comp, Category.assoc]
    _ = (ρ_ A).inv ≫ (A ◁ η ≫ μ) ≫ δ := by rw [h.frobenius_left]; simp only [Category.assoc]
    _ = δ := by rw [MonObj.mul_one]; simp

/-- Step 4. The comultiplication that belongs to `γ` has the value `γ` on the unit. -/
theorem unit_bendRight (γ : 𝟙_ C ⟶ A ⊗ A) : η ≫ bendRight γ = γ := by
  calc η ≫ bendRight γ = 𝟙 _ ⊗≫ (η ▷ 𝟙_ C ≫ A ◁ γ) ⊗≫ μ ▷ A := by unfold bendRight; monoidal
    _ = 𝟙 _ ⊗≫ γ ⊗≫ (η ▷ A ≫ μ) ▷ A := by rw [← whisker_exchange]; monoidal
    _ = γ := by rw [MonObj.one_mul]; monoidal

/-- With a form as in (1) the object `A` is its own left dual. -/
@[reducible] def selfDual (h : IsForm ε γ) : ExactPairing A A where
  coevaluation' := γ
  evaluation' := μ ≫ ε
  coevaluation_evaluation' := by
    rw [← cancel_epi (ρ_ A).inv, ← cancel_mono (λ_ A).hom]
    simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id] using h.left
  evaluation_coevaluation' := by
    rw [← cancel_epi (λ_ A).inv, ← cancel_mono (ρ_ A).hom]
    simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id] using h.right

/-- The equivalence of (1) and (2), the uniqueness and the formulas. -/
theorem general (ε : A ⟶ 𝟙_ C) :
    ((∃ γ, IsForm ε γ) ↔ ∃ δ, IsComul ε δ) ∧
    (∀ γ γ', IsForm ε γ → IsForm ε γ' → γ = γ') ∧
    (∀ δ δ', IsComul ε δ → IsComul ε δ' → δ = δ') ∧
    (∀ γ δ, IsForm ε γ → IsComul ε δ →
      γ = η ≫ δ ∧ δ = bendRight γ ∧ δ = bendLeft γ) := by
  have key : ∀ γ δ, IsForm ε γ → IsComul ε δ → γ = η ≫ δ := fun γ δ h h' =>
    form_unique (isForm h') h
  refine ⟨⟨fun ⟨γ, h⟩ => ⟨_, isComul h⟩, fun ⟨δ, h⟩ => ⟨_, isForm h⟩⟩,
    fun γ γ' h h' => form_unique h' h, fun δ δ' h h' => ?_, fun γ δ h h' => ?_⟩
  · rw [comul_formula h, comul_formula h', form_unique (isForm h') (isForm h)]
  · have e : δ = bendRight γ := by rw [key γ δ h h']; exact comul_formula h'
    exact ⟨key γ δ h h', e, e.trans (bend_eq h)⟩

end General

section VectorSpaces

variable {k : Type u} [Field k] {A : Type u} [Ring A] [Algebra k A]

/-- An algebra over `k` as a monoid in the category of vector spaces. -/
noncomputable instance algebraMonoid : MonObj (ModuleCat.of k A) where
  one := ModuleCat.ofHom (Algebra.linearMap k A)
  mul := ModuleCat.ofHom (LinearMap.mul' k A)
  one_mul := by
    ext : 1
    apply TensorProduct.ext'
    intro c a
    exact (Algebra.smul_def c a).symm
  mul_one := by
    ext : 1
    apply TensorProduct.ext'
    intro a c
    exact ((Algebra.smul_def c a).trans (Algebra.commutes c a)).symm
  mul_assoc := by
    ext : 1
    apply TensorProduct.ext_threefold
    intro a b c
    exact mul_assoc a b c

/-- The linear form `ε` as an arrow to the unit. -/
noncomputable def counit (ε : A →ₗ[k] k) : ModuleCat.of k A ⟶ 𝟙_ (ModuleCat.{u} k) :=
  ModuleCat.ofHom ε

/-- The first equation in (1) for an element: `(β ⊗ 1)(a ⊗ t) = a`. -/
theorem left_iff (ε : A →ₗ[k] k) (γ : 𝟙_ (ModuleCat.{u} k) ⟶ ModuleCat.of k A ⊗ ModuleCat.of k A) :
    ((ρ_ (ModuleCat.of k A)).inv ≫ ModuleCat.of k A ◁ γ ≫ (α_ _ _ _).inv ≫
      (μ ≫ counit ε) ▷ ModuleCat.of k A ≫ (λ_ (ModuleCat.of k A)).hom = 𝟙 _) ↔
    ∀ a : A, TensorProduct.lid k A ((ε ∘ₗ LinearMap.mul' k A).rTensor A
      ((TensorProduct.assoc k A A A).symm (a ⊗ₜ[k] (γ.hom (1 : k) : A ⊗[k] A)))) = a := by
  constructor
  · intro h a
    exact congrArg (fun f => f.hom a) h
  · intro h
    ext a
    exact h a

/-- The second equation in (1) for an element: `(1 ⊗ β)(t ⊗ a) = a`. -/
theorem right_iff (ε : A →ₗ[k] k) (γ : 𝟙_ (ModuleCat.{u} k) ⟶ ModuleCat.of k A ⊗ ModuleCat.of k A) :
    ((λ_ (ModuleCat.of k A)).inv ≫ γ ▷ ModuleCat.of k A ≫ (α_ _ _ _).hom ≫
      ModuleCat.of k A ◁ (μ ≫ counit ε) ≫ (ρ_ (ModuleCat.of k A)).hom = 𝟙 _) ↔
    ∀ a : A, TensorProduct.rid k A ((ε ∘ₗ LinearMap.mul' k A).lTensor A
      ((TensorProduct.assoc k A A A) ((γ.hom (1 : k) : A ⊗[k] A) ⊗ₜ[k] a))) = a := by
  constructor
  · intro h a
    exact congrArg (fun f => f.hom a) h
  · intro h
    ext a
    exact h a

/-- Step 5. For vector spaces (1) says that the dimension is finite and that the form is not
degenerate. -/
theorem vector_spaces (ε : A →ₗ[k] k) :
    (∃ γ, IsForm (counit ε) γ) ↔
      FiniteDimensional k A ∧ ∀ a : A, a ≠ 0 → ∃ b, ε (a * b) ≠ 0 := by
  classical
  constructor
  · rintro ⟨γ, h⟩
    obtain ⟨s, hs⟩ := TensorProduct.exists_finset (γ.hom (1 : k) : A ⊗[k] A)
    have formula : ∀ a : A, a = ∑ i ∈ s, ε (a * i.1) • i.2 := by
      intro a
      have := (left_iff ε γ).1 h.left a
      rw [hs] at this
      simpa [TensorProduct.tmul_sum] using this.symm
    refine ⟨⟨⟨s.image Prod.snd, eq_top_iff.2 fun a _ => ?_⟩⟩, fun a ha => ?_⟩
    · rw [formula a]
      exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _
        (Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hi)))
    · by_contra hb
      push Not at hb
      exact ha (by rw [formula a]; exact Finset.sum_eq_zero fun i _ => by rw [hb, zero_smul])
  · rintro ⟨_, hn⟩
    let e := Module.finBasis k A
    let B : Matrix _ _ k := Matrix.of fun i j => ε (e i * e j)
    have hB : IsUnit B := by
      rw [← Matrix.vecMul_injective_iff_isUnit]
      refine (injective_iff_map_eq_zero B.vecMulLinear).2 fun x hx => ?_
      have h0 : ∑ i, x i • e i = 0 := by
        by_contra ha
        obtain ⟨b, hb⟩ := hn _ ha
        apply hb
        rw [← e.sum_repr b, Finset.mul_sum, map_sum]
        refine Finset.sum_eq_zero fun j _ => ?_
        have := congrFun hx j
        simp only [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, B, Matrix.of_apply,
          Pi.zero_apply] at this
        rw [mul_smul_comm, map_smul, Finset.sum_mul, map_sum]
        simp only [smul_mul_assoc, map_smul, smul_eq_mul]
        rw [this, mul_zero]
      exact funext (Fintype.linearIndependent_iff.1 e.linearIndependent x h0)
    have hdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).1 hB
    have h1 : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B hdet
    have h2 : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B hdet
    obtain ⟨c, hc1, hc2⟩ : ∃ c : _ → _ → k,
        (∀ l j, ∑ i, c i j * ε (e l * e i) = if l = j then 1 else 0) ∧
        (∀ i l, ∑ j, c i j * ε (e j * e l) = if i = l then 1 else 0) := by
      refine ⟨fun i j => B⁻¹ i j, fun l j => ?_, fun i l => ?_⟩
      · rw [← Matrix.one_apply, ← h1, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      · rw [← Matrix.one_apply, ← h2, Matrix.mul_apply]
        rfl
    obtain ⟨t, ht⟩ : ∃ t : A ⊗[k] A, t = ∑ i, ∑ j, c i j • (e i ⊗ₜ[k] e j) := ⟨_, rfl⟩
    let γ : 𝟙_ (ModuleCat.{u} k) ⟶ ModuleCat.of k A ⊗ ModuleCat.of k A :=
      ModuleCat.ofHom (LinearMap.toSpanSingleton k (A ⊗[k] A) t)
    have hγ : (γ.hom (1 : k) : A ⊗[k] A) = t := one_smul k t
    refine ⟨γ, (left_iff ε γ).2 ?_, (right_iff ε γ).2 ?_⟩
    · rw [hγ]
      suffices H : (TensorProduct.lid k A).toLinearMap ∘ₗ (ε ∘ₗ LinearMap.mul' k A).rTensor A ∘ₗ
          (TensorProduct.assoc k A A A).symm.toLinearMap ∘ₗ (TensorProduct.mk k A (A ⊗[k] A)).flip t
          = LinearMap.id from fun a => LinearMap.congr_fun H a
      refine e.ext fun l => ?_
      calc _ = ∑ i, ∑ j, (c i j * ε (e l * e i)) • e j := by
            simp [ht, smul_smul]
        _ = ∑ j, (∑ i, c i j * ε (e l * e i)) • e j := by
            rw [Finset.sum_comm]; simp only [Finset.sum_smul]
        _ = e l := by simp [hc1]
    · rw [hγ]
      suffices H : (TensorProduct.rid k A).toLinearMap ∘ₗ (ε ∘ₗ LinearMap.mul' k A).lTensor A ∘ₗ
          (TensorProduct.assoc k A A A).toLinearMap ∘ₗ TensorProduct.mk k (A ⊗[k] A) A t
          = LinearMap.id from fun a => LinearMap.congr_fun H a
      refine e.ext fun l => ?_
      calc _ = ∑ i, ∑ j, (c i j * ε (e j * e l)) • e i := by
            simp [ht, smul_smul]
        _ = ∑ i, (∑ j, c i j * ε (e j * e l)) • e i := by simp only [Finset.sum_smul]
        _ = e l := by simp [hc2]

open Polynomial in
/-- Step 5. The algebra `k[x]/(x^n)`, `n ≥ 1`, with the coefficient of `x^(n-1)`. -/
theorem truncated (k : Type u) [Field k] (n : ℕ) (hn : 1 ≤ n) :
    ∃ ε : (k[X] ⧸ Ideal.span {(X : k[X]) ^ n}) →ₗ[k] k,
      (∀ p : k[X], ε (Ideal.Quotient.mk _ p) = p.coeff (n - 1)) ∧
      ∃ γ, IsForm (counit ε) γ := by
  let I := Ideal.span {(X : k[X]) ^ n}
  have hI : I.restrictScalars k ≤ LinearMap.ker (lcoeff k (n - 1)) := by
    intro p hp
    have : (X : k[X]) ^ n ∣ p := Ideal.mem_span_singleton.1 hp
    exact X_pow_dvd_iff.1 this (n - 1) (by omega)
  let ε : (k[X] ⧸ I) →ₗ[k] k := ((I.restrictScalars k).liftQ (lcoeff k (n - 1)) hI) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv k I).symm.toLinearMap
  have hε : ∀ p : k[X], ε (Ideal.Quotient.mk _ p) = p.coeff (n - 1) := fun p => rfl
  refine ⟨ε, hε, (vector_spaces ε).2 ⟨(monic_X_pow n).finite_quotient, fun a ha => ?_⟩⟩
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  have hp : ¬ (X : k[X]) ^ n ∣ p := fun h =>
    ha (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 h))
  rw [X_pow_dvd_iff] at hp
  push Not at hp
  obtain ⟨j, hj, hpj⟩ := hp
  refine ⟨Ideal.Quotient.mk _ (X ^ (n - 1 - j)), ?_⟩
  rw [← map_mul, hε, coeff_mul_X_pow', ite_eq_left (by omega)]
  rwa [show n - 1 - (n - 1 - j) = j by omega]

open MvPolynomial in
/-- The ideal `(x², xy, y²)` of `k[x,y]`. -/
noncomputable abbrev squares (k : Type u) [Field k] : Ideal (MvPolynomial (Fin 2) k) :=
  Ideal.span {(X 0 : MvPolynomial (Fin 2) k) ^ 2, X 0 * X 1, X 1 ^ 2}

open MvPolynomial in
/-- Step 5. The algebra `k[x,y]/(x², xy, y²)` has no linear form as in (1). -/
theorem no_form (k : Type u) [Field k] (ε : (MvPolynomial (Fin 2) k ⧸ squares k) →ₗ[k] k) :
    ¬ ∃ γ, IsForm (counit ε) γ := by
  rw [vector_spaces]
  rintro ⟨-, hn⟩
  let x : MvPolynomial (Fin 2) k ⧸ squares k := Ideal.Quotient.mk (squares k) (X 0)
  let y : MvPolynomial (Fin 2) k ⧸ squares k := Ideal.Quotient.mk (squares k) (X 1)
  have hxx : x * x = 0 := by
    rw [← map_mul, ← pow_two]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (by simp))
  have hxy : x * y = 0 := by
    rw [← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (by simp))
  have hyy : y * y = 0 := by
    rw [← map_mul, ← pow_two]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (by simp))
  -- The elements `x` and `y` are linearly independent.
  let f : MvPolynomial (Fin 2) k →ₐ[k] TrivSqZeroExt k (k × k) :=
    aeval ![TrivSqZeroExt.inr (1, 0), TrivSqZeroExt.inr (0, 1)]
  have hf : ∀ p ∈ squares k, f p = 0 := by
    intro p hp
    have : squares k ≤ RingHom.ker f.toRingHom := by
      rw [Ideal.span_le]
      rintro q (rfl | rfl | rfl) <;> simp [f, RingHom.mem_ker, pow_two]
    exact this hp
  have indep : ∀ c d : k, c • x + d • y = 0 → c = 0 ∧ d = 0 := by
    intro c d h
    have h' : Ideal.Quotient.mk (squares k) (c • X 0 + d • X 1) = 0 := h
    have := congrArg TrivSqZeroExt.snd (hf _ (Ideal.Quotient.eq_zero_iff_mem.1 h'))
    simpa [f] using this
  -- For an element of their span the product with `b` is a multiple.
  have mult : ∀ (c d : k) (b : MvPolynomial (Fin 2) k ⧸ squares k),
      ∃ r : k, (c • x + d • y) * b = r • (c • x + d • y) := by
    intro c d b
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
    induction p using MvPolynomial.induction_on with
    | C r =>
      refine ⟨r, ?_⟩
      have hr : Ideal.Quotient.mk (squares k) (C r) = r • 1 := by
        rw [← map_one (Ideal.Quotient.mk (squares k)), C_eq_smul_one]; rfl
      rw [hr, mul_smul_comm, _root_.mul_one]
    | add p q hp hq =>
      obtain ⟨r, hr⟩ := hp
      obtain ⟨s, hs⟩ := hq
      exact ⟨r + s, by rw [map_add, mul_add, hr, hs, add_smul]⟩
    | mul_X p i hp =>
      obtain ⟨r, hr⟩ := hp
      refine ⟨0, ?_⟩
      rw [map_mul, ← _root_.mul_assoc, hr, zero_smul, smul_mul_assoc]
      have : (c • x + d • y) * Ideal.Quotient.mk (squares k) (X i) = 0 := by
        fin_cases i
        · change (c • x + d • y) * x = 0
          rw [add_mul, smul_mul_assoc, smul_mul_assoc, hxx, mul_comm y x, hxy]; simp
        · change (c • x + d • y) * y = 0
          rw [add_mul, smul_mul_assoc, smul_mul_assoc, hxy, hyy]; simp
      rw [this, smul_zero]
  -- An element of the span, not zero, on which `ε` vanishes.
  obtain ⟨c, d, hcd, h0⟩ : ∃ c d : k, c • x + d • y ≠ 0 ∧ ε (c • x + d • y) = 0 := by
    by_cases hx : ε x = 0
    · exact ⟨1, 0, fun h => one_ne_zero (indep 1 0 h).1, by simp [hx]⟩
    · refine ⟨ε y, - ε x, fun h => hx (neg_eq_zero.1 (indep _ _ h).2), ?_⟩
      simp only [map_add, map_smul, smul_eq_mul]
      ring
  obtain ⟨b, hb⟩ := hn _ hcd
  obtain ⟨r, hr⟩ := mult c d b
  exact hb (by rw [hr, map_smul, h0, smul_zero])

end VectorSpaces

/-- **cat.monoidal.frobenius.proof**, all parts: the equivalence of (1) and (2) with the uniqueness
and the formulas in any monoidal category, the meaning of (1) for algebras over a field, and the two
examples. -/
theorem frobenius :
    (∀ {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : C} [MonObj A] (ε : A ⟶ 𝟙_ C),
      ((∃ γ, IsForm ε γ) ↔ ∃ δ, IsComul ε δ) ∧
      (∀ γ γ', IsForm ε γ → IsForm ε γ' → γ = γ') ∧
      (∀ δ δ', IsComul ε δ → IsComul ε δ' → δ = δ') ∧
      (∀ γ δ, IsForm ε γ → IsComul ε δ → γ = η ≫ δ ∧
        δ = (ρ_ A).inv ≫ A ◁ γ ≫ (α_ A A A).inv ≫ μ ▷ A ∧
        δ = (λ_ A).inv ≫ γ ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ)) ∧
    (∀ {k : Type u} [Field k] {A : Type u} [Ring A] [Algebra k A] (ε : A →ₗ[k] k),
      (∃ γ, IsForm (counit ε) γ) ↔
        FiniteDimensional k A ∧ ∀ a : A, a ≠ 0 → ∃ b, ε (a * b) ≠ 0) ∧
    (∀ (k : Type u) [Field k] (n : ℕ), 1 ≤ n →
      ∃ ε : (Polynomial k ⧸ Ideal.span {(Polynomial.X : Polynomial k) ^ n}) →ₗ[k] k,
        (∀ p : Polynomial k, ε (Ideal.Quotient.mk _ p) = p.coeff (n - 1)) ∧
        ∃ γ, IsForm (counit ε) γ) ∧
    (∀ (k : Type u) [Field k] (ε : (MvPolynomial (Fin 2) k ⧸ squares k) →ₗ[k] k),
      ¬ ∃ γ, IsForm (counit ε) γ) :=
  ⟨fun ε => general ε, fun ε => vector_spaces ε, fun k _ n hn => truncated k n hn,
    fun k _ ε => no_form k ε⟩

end Arche.Lessons.Monoidal.Frobenius
