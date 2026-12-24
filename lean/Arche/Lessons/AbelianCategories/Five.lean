import Arche.Lessons.AbelianCategories.Elements

/-!
# The five lemma in an abelian category

Certificate for `cat.abelian.five.proof`: one chase with generalised elements, and its dual.
-/

open CategoryTheory CategoryTheory.Limits
open Arche.Lessons.AbelianCategories.Exactness Arche.Lessons.AbelianCategories.Elements

universe v u

namespace Arche.Lessons.AbelianCategories.Five

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Step 1. -/
lemma mono_middle {A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ : C}
    (a₁ : A₁ ⟶ A₂) (a₂ : A₂ ⟶ A₃) (a₃ : A₃ ⟶ A₄)
    (b₁ : B₁ ⟶ B₂) (b₂ : B₂ ⟶ B₃) (b₃ : B₃ ⟶ B₄)
    (φ₁ : A₁ ⟶ B₁) (φ₂ : A₂ ⟶ B₂) (φ₃ : A₃ ⟶ B₃) (φ₄ : A₄ ⟶ B₄)
    (h₁ : a₁ ≫ φ₂ = φ₁ ≫ b₁) (h₂ : a₂ ≫ φ₃ = φ₂ ≫ b₂) (h₃ : a₃ ≫ φ₄ = φ₃ ≫ b₃)
    (hA₂ : ExactAt a₁ a₂) (hA₃ : ExactAt a₂ a₃) (hB₂ : ExactAt b₁ b₂)
    [Epi φ₁] [Mono φ₂] [Mono φ₄] : Mono φ₃ := by
  rw [mono_iff_zero]
  intro T x hx
  have h0 : x ≫ a₃ = 0 := by
    rw [← cancel_mono φ₄, Category.assoc, h₃, ← Category.assoc, hx, zero_comp, zero_comp]
  obtain ⟨S, p, y, hp, hy⟩ := exists_lift_of_exactAt hA₃ x h0
  have h1 : (y ≫ φ₂) ≫ b₂ = 0 := by
    rw [Category.assoc, ← h₂, ← Category.assoc, hy, Category.assoc, hx, comp_zero]
  obtain ⟨S', p', z, hp', hz⟩ := exists_lift_of_exactAt hB₂ _ h1
  obtain ⟨S'', p'', w, hp'', hw⟩ := exists_lift_of_epi φ₁ z
  have h2 : p'' ≫ p' ≫ y = w ≫ a₁ := by
    rw [← cancel_mono φ₂, Category.assoc, Category.assoc, ← hz, ← Category.assoc, ← hw,
      Category.assoc, Category.assoc, h₁]
  have h3 : (p'' ≫ p' ≫ p) ≫ x = 0 := by
    rw [Category.assoc, Category.assoc, ← hy, ← Category.assoc p', ← Category.assoc p'', h2,
      Category.assoc, hA₂.1, comp_zero]
  exact zero_of_epi_comp _ h3

/-- Step 2, by the first step in the opposite category. -/
lemma epi_middle {A₂ A₃ A₄ A₅ B₂ B₃ B₄ B₅ : C}
    (a₂ : A₂ ⟶ A₃) (a₃ : A₃ ⟶ A₄) (a₄ : A₄ ⟶ A₅)
    (b₂ : B₂ ⟶ B₃) (b₃ : B₃ ⟶ B₄) (b₄ : B₄ ⟶ B₅)
    (φ₂ : A₂ ⟶ B₂) (φ₃ : A₃ ⟶ B₃) (φ₄ : A₄ ⟶ B₄) (φ₅ : A₅ ⟶ B₅)
    (h₂ : a₂ ≫ φ₃ = φ₂ ≫ b₂) (h₃ : a₃ ≫ φ₄ = φ₃ ≫ b₃) (h₄ : a₄ ≫ φ₅ = φ₄ ≫ b₄)
    (hA₄ : ExactAt a₃ a₄) (hB₃ : ExactAt b₂ b₃) (hB₄ : ExactAt b₃ b₄)
    [Mono φ₅] [Epi φ₂] [Epi φ₄] : Epi φ₃ := by
  have := mono_middle b₄.op b₃.op b₂.op a₄.op a₃.op a₂.op φ₅.op φ₄.op φ₃.op φ₂.op
    (by rw [← op_comp, ← op_comp, h₄]) (by rw [← op_comp, ← op_comp, h₃])
    (by rw [← op_comp, ← op_comp, h₂]) ((exactAt_op _ _).1 hB₄) ((exactAt_op _ _).1 hB₃)
    ((exactAt_op _ _).1 hA₄)
  exact (op_mono_iff φ₃).1 this

/-- `cat.abelian.five.proof`: parts (a), (b) and (c). -/
theorem five {A₁ A₂ A₃ A₄ A₅ B₁ B₂ B₃ B₄ B₅ : C}
    (a₁ : A₁ ⟶ A₂) (a₂ : A₂ ⟶ A₃) (a₃ : A₃ ⟶ A₄) (a₄ : A₄ ⟶ A₅)
    (b₁ : B₁ ⟶ B₂) (b₂ : B₂ ⟶ B₃) (b₃ : B₃ ⟶ B₄) (b₄ : B₄ ⟶ B₅)
    (φ₁ : A₁ ⟶ B₁) (φ₂ : A₂ ⟶ B₂) (φ₃ : A₃ ⟶ B₃) (φ₄ : A₄ ⟶ B₄) (φ₅ : A₅ ⟶ B₅)
    (h₁ : a₁ ≫ φ₂ = φ₁ ≫ b₁) (h₂ : a₂ ≫ φ₃ = φ₂ ≫ b₂)
    (h₃ : a₃ ≫ φ₄ = φ₃ ≫ b₃) (h₄ : a₄ ≫ φ₅ = φ₄ ≫ b₄)
    (hA₂ : ExactAt a₁ a₂) (hA₃ : ExactAt a₂ a₃) (hA₄ : ExactAt a₃ a₄)
    (hB₂ : ExactAt b₁ b₂) (hB₃ : ExactAt b₂ b₃) (hB₄ : ExactAt b₃ b₄) :
    (Epi φ₁ → Mono φ₂ → Mono φ₄ → Mono φ₃) ∧
    (Mono φ₅ → Epi φ₂ → Epi φ₄ → Epi φ₃) ∧
    (Epi φ₁ → IsIso φ₂ → IsIso φ₄ → Mono φ₅ → IsIso φ₃) := by
  have ha : Epi φ₁ → Mono φ₂ → Mono φ₄ → Mono φ₃ := fun _ _ _ =>
    mono_middle a₁ a₂ a₃ b₁ b₂ b₃ φ₁ φ₂ φ₃ φ₄ h₁ h₂ h₃ hA₂ hA₃ hB₂
  have hb : Mono φ₅ → Epi φ₂ → Epi φ₄ → Epi φ₃ := fun _ _ _ =>
    epi_middle a₂ a₃ a₄ b₂ b₃ b₄ φ₂ φ₃ φ₄ φ₅ h₂ h₃ h₄ hA₄ hB₃ hB₄
  refine ⟨ha, hb, fun h1 h2 h4 h5 => ?_⟩
  have := ha h1 inferInstance inferInstance
  have := hb h5 inferInstance inferInstance
  exact isIso_of_both φ₃

end Arche.Lessons.AbelianCategories.Five
