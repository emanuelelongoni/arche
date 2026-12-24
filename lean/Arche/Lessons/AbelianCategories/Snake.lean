import Arche.Lessons.AbelianCategories.Elements

/-!
# The snake lemma in an abelian category

Certificate for `cat.abelian.snake.proof`. The connecting morphism comes from the pullback of `g` and
the kernel of `γ`; exactness is chased with generalised elements at each of the four places.
Mathlib's snake lemma is not used.
-/

open CategoryTheory CategoryTheory.Limits
open Arche.Lessons.AbelianCategories.Exactness Arche.Lessons.AbelianCategories.Elements

universe v u

namespace Arche.Lessons.AbelianCategories.Snake

variable {C : Type u} [Category.{v} C] [Abelian C]
  {A B D A' B' D' : C} {f : A ⟶ B} {g : B ⟶ D} {f' : A' ⟶ B'} {g' : B' ⟶ D'}
  {α : A ⟶ A'} {β : B ⟶ B'} {γ : D ⟶ D'}

/-- The property of the connecting morphism in part (a). -/
def IsConnecting (g : B ⟶ D) (f' : A' ⟶ B') (α : A ⟶ A') (β : B ⟶ B') (γ : D ⟶ D')
    (δ : kernel γ ⟶ cokernel α) : Prop :=
  ∀ (T : C) (x : T ⟶ B) (c : T ⟶ kernel γ) (a' : T ⟶ A'),
    x ≫ g = c ≫ kernel.ι γ → x ≫ β = a' ≫ f' → c ≫ δ = a' ≫ cokernel.π α

/-- Step 1. -/
lemma existsUnique_connecting (h₁ : f ≫ β = α ≫ f') (h₂ : g ≫ γ = β ≫ g')
    (hA : ExactAt f g) [Epi g] (hB : ExactAt f' g') [Mono f'] :
    ∃! δ : kernel γ ⟶ cokernel α, IsConnecting g f' α β γ δ := by
  -- the pullback `P`
  obtain ⟨P, b, p, hP⟩ : ∃ (P : C) (b : P ⟶ B) (p : P ⟶ kernel γ),
    IsPullback b p g (kernel.ι γ) := ⟨_, _, _, isPullback_kernel g (kernel.ι γ)⟩
  have hp : Epi p := epi_of_isPullback hP
  have h0 : (b ≫ β) ≫ g' = 0 := by
    rw [Category.assoc, ← h₂, ← Category.assoc, hP.w, Category.assoc, kernel.condition, comp_zero]
  obtain ⟨s, hs, -⟩ := (isKer_of_exactAt hB).2 _ _ h0
  -- `qs` does not depend on the first component
  have key : ∀ (T : C) (j : T ⟶ P), j ≫ p = 0 → j ≫ s ≫ cokernel.π α = 0 := by
    intro T j hj
    have h3 : (j ≫ b) ≫ g = 0 := by
      rw [Category.assoc, hP.w, ← Category.assoc, hj, zero_comp]
    obtain ⟨S, p₁, a, hp₁, ha⟩ := exists_lift_of_exactAt hA _ h3
    have h4 : p₁ ≫ j ≫ s = a ≫ α := by
      rw [← cancel_mono f', Category.assoc, Category.assoc, Category.assoc, hs, ← h₁,
        ← Category.assoc a, ha, Category.assoc, Category.assoc]
    refine zero_of_epi_comp p₁ ?_
    rw [← Category.assoc j, ← Category.assoc p₁, h4, Category.assoc, cokernel.condition, comp_zero]
  obtain ⟨δ, hδ, -⟩ := exists_factor p (s ≫ cokernel.π α) key
  refine ⟨δ, fun T x c a' hx hx' => ?_, fun δ' h' => ?_⟩
  · obtain ⟨t, ht₁, ht₂⟩ : ∃ t : T ⟶ P, t ≫ b = x ∧ t ≫ p = c :=
      ⟨hP.lift x c hx, hP.lift_fst _ _ _, hP.lift_snd _ _ _⟩
    have h5 : t ≫ s = a' := by
      rw [← cancel_mono f', Category.assoc, hs, ← Category.assoc, ht₁, hx']
    rw [← ht₂, Category.assoc, hδ, ← Category.assoc, h5]
  · rw [← cancel_epi p, hδ]
    exact h' P b p s hP.w hs.symm

/-- Step 2. -/
lemma exact_kernel_right (h₁ : f ≫ β = α ≫ f') (h₂ : g ≫ γ = β ≫ g')
    [Epi g] (hB : ExactAt f' g') [Mono f']
    (δ : kernel γ ⟶ cokernel α) (hδ : IsConnecting g f' α β γ δ) (hfg : f ≫ g = 0) :
    ExactAt (kernel.map β γ g g' h₂.symm) δ := by
  rw [exactAt_iff_elements]
  constructor
  · have := hδ _ (kernel.ι β) (kernel.map β γ g g' h₂.symm) 0 (by simp) (by simp)
    rw [this, zero_comp]
  · intro T c hc
    obtain ⟨S, p₁, x, hp₁, hx⟩ := exists_lift_of_epi g (c ≫ kernel.ι γ)
    have h0 : (x ≫ β) ≫ g' = 0 := by
      rw [Category.assoc, ← h₂, ← Category.assoc, hx]; simp
    obtain ⟨a', ha', -⟩ := (isKer_of_exactAt hB).2 _ _ h0
    have h3 : a' ≫ cokernel.π α = 0 := by
      rw [← hδ S x (p₁ ≫ c) a' (by rw [hx, Category.assoc]) ha'.symm, Category.assoc, hc, comp_zero]
    obtain ⟨S₂, p₂, a, hp₂, ha⟩ :=
      exists_lift_of_exactAt (isCoker_exactAt (isCoker_cokernel α)) a' h3
    have hy : (p₂ ≫ x - a ≫ f) ≫ β = 0 := by
      rw [Preadditive.sub_comp, Category.assoc, Category.assoc, h₁, ← ha', ← Category.assoc a, ha,
        Category.assoc, sub_self]
    refine ⟨S₂, p₂ ≫ p₁, kernel.lift β _ hy, epi_comp _ _, ?_⟩
    rw [← cancel_mono (kernel.ι γ)]
    simp [hfg, hx]

/-- Step 3. -/
lemma exact_cokernel_left (h₁ : f ≫ β = α ≫ f') (h₂ : g ≫ γ = β ≫ g')
    [Epi g] (hB : ExactAt f' g') [Mono f']
    (δ : kernel γ ⟶ cokernel α) (hδ : IsConnecting g f' α β γ δ) :
    ExactAt δ (cokernel.map α β f f' h₁) := by
  rw [exactAt_iff_elements]
  constructor
  · obtain ⟨P, b, p, hP⟩ : ∃ (P : C) (b : P ⟶ B) (p : P ⟶ kernel γ),
      IsPullback b p g (kernel.ι γ) := ⟨_, _, _, isPullback_kernel g (kernel.ι γ)⟩
    have hp : Epi p := epi_of_isPullback hP
    have h0 : (b ≫ β) ≫ g' = 0 := by
      rw [Category.assoc, ← h₂, ← Category.assoc, hP.w, Category.assoc, kernel.condition, comp_zero]
    obtain ⟨s, hs, -⟩ := (isKer_of_exactAt hB).2 _ _ h0
    refine zero_of_epi_comp p ?_
    rw [← Category.assoc, hδ P b p s hP.w hs.symm, Category.assoc, cokernel.π_desc,
      ← Category.assoc, hs, Category.assoc, cokernel.condition, comp_zero]
  · intro T z hz
    obtain ⟨S₁, p₁, a', hp₁, ha'⟩ := exists_lift_of_epi (cokernel.π α) z
    have h0 : (a' ≫ f') ≫ cokernel.π β = 0 := by
      have : cokernel.π α ≫ cokernel.map α β f f' h₁ = f' ≫ cokernel.π β := by simp
      rw [Category.assoc, ← this, ← Category.assoc, ha', Category.assoc, hz, comp_zero]
    obtain ⟨S₂, p₂, x, hp₂, hx⟩ :=
      exists_lift_of_exactAt (isCoker_exactAt (isCoker_cokernel β)) _ h0
    have h3 : (x ≫ g) ≫ γ = 0 := by
      rw [Category.assoc, h₂, ← Category.assoc, hx, Category.assoc, Category.assoc, hB.1,
        comp_zero, comp_zero]
    refine ⟨S₂, p₂ ≫ p₁, kernel.lift γ _ h3, epi_comp _ _, ?_⟩
    rw [hδ S₂ x (kernel.lift γ _ h3) (p₂ ≫ a') (by simp) (by rw [hx, Category.assoc]),
      Category.assoc, ha', Category.assoc]

/-- Step 4, the first place. -/
lemma exact_kernel_middle (h₁ : f ≫ β = α ≫ f') (h₂ : g ≫ γ = β ≫ g')
    (hA : ExactAt f g) [Mono f'] :
    ExactAt (kernel.map α β f f' h₁.symm) (kernel.map β γ g g' h₂.symm) := by
  rw [exactAt_iff_elements]
  constructor
  · rw [← cancel_mono (kernel.ι γ)]
    simp [hA.1]
  · intro T x hx
    have h0 : (x ≫ kernel.ι β) ≫ g = 0 := by
      have : kernel.map β γ g g' h₂.symm ≫ kernel.ι γ = kernel.ι β ≫ g := by simp
      rw [Category.assoc, ← this, ← Category.assoc, hx, zero_comp]
    obtain ⟨S, p₁, a, hp₁, ha⟩ := exists_lift_of_exactAt hA _ h0
    have h3 : a ≫ α = 0 := by
      rw [← cancel_mono f', Category.assoc, ← h₁, ← Category.assoc, ha]; simp
    refine ⟨S, p₁, kernel.lift α a h3, hp₁, ?_⟩
    rw [← cancel_mono (kernel.ι β)]
    simp [ha]

/-- Step 4, the second place. -/
lemma exact_cokernel_middle (h₁ : f ≫ β = α ≫ f') (h₂ : g ≫ γ = β ≫ g')
    [Epi g] (hB : ExactAt f' g') [Mono f'] :
    ExactAt (cokernel.map α β f f' h₁) (cokernel.map β γ g g' h₂) := by
  rw [exactAt_iff_elements]
  constructor
  · rw [← cancel_epi (cokernel.π α)]
    simp [reassoc_of% hB.1]
  · intro T z hz
    obtain ⟨S₁, p₁, y, hp₁, hy⟩ := exists_lift_of_epi (cokernel.π β) z
    have h0 : (y ≫ g') ≫ cokernel.π γ = 0 := by
      have : cokernel.π β ≫ cokernel.map β γ g g' h₂ = g' ≫ cokernel.π γ := by simp
      rw [Category.assoc, ← this, ← Category.assoc, hy, Category.assoc, hz, comp_zero]
    obtain ⟨S₂, p₂, c, hp₂, hc⟩ :=
      exists_lift_of_exactAt (isCoker_exactAt (isCoker_cokernel γ)) _ h0
    obtain ⟨S₃, p₃, x, hp₃, hx⟩ := exists_lift_of_epi g c
    have h3 : (p₃ ≫ p₂ ≫ y - x ≫ β) ≫ g' = 0 := by
      rw [Preadditive.sub_comp, Category.assoc, Category.assoc, Category.assoc, ← hc, ← h₂,
        ← Category.assoc x, hx, Category.assoc, sub_self]
    obtain ⟨a', ha', -⟩ := (isKer_of_exactAt hB).2 _ _ h3
    refine ⟨S₃, p₃ ≫ p₂ ≫ p₁, a' ≫ cokernel.π α, inferInstance, ?_⟩
    rw [Category.assoc, cokernel.π_desc, ← Category.assoc, ha']
    simp [hy]

/-- Step 5. -/
lemma mono_first (h₁ : f ≫ β = α ≫ f') [Mono f] : Mono (kernel.map α β f f' h₁.symm) := by
  have h : kernel.map α β f f' h₁.symm ≫ kernel.ι β = kernel.ι α ≫ f := by simp
  have : Mono (kernel.map α β f f' h₁.symm ≫ kernel.ι β) := by rw [h]; exact mono_comp _ _
  exact mono_of_mono _ (kernel.ι β)

lemma epi_last (h₂ : g ≫ γ = β ≫ g') [Epi g'] : Epi (cokernel.map β γ g g' h₂) := by
  have h : cokernel.π β ≫ cokernel.map β γ g g' h₂ = g' ≫ cokernel.π γ := by simp
  have : Epi (cokernel.π β ≫ cokernel.map β γ g g' h₂) := by rw [h]; exact epi_comp _ _
  exact epi_of_epi (cokernel.π β) _

/-- `cat.abelian.snake.proof`: parts (a) and (b). The rows `A → B → D → 0` and `0 → A' → B' → D'` are
exact, `kernel.map` and `cokernel.map` are the morphisms given by `f`, `g`, `f'`, `g'`. -/
theorem snake (f : A ⟶ B) (g : B ⟶ D) (f' : A' ⟶ B') (g' : B' ⟶ D')
    (α : A ⟶ A') (β : B ⟶ B') (γ : D ⟶ D') (h₁ : f ≫ β = α ≫ f') (h₂ : g ≫ γ = β ≫ g')
    (hA : ExactAt f g) (hg : Epi g) (hf' : Mono f') (hB : ExactAt f' g') :
    (∃! δ : kernel γ ⟶ cokernel α, IsConnecting g f' α β γ δ) ∧
    (∀ δ : kernel γ ⟶ cokernel α, IsConnecting g f' α β γ δ →
      ExactAt (kernel.map α β f f' h₁.symm) (kernel.map β γ g g' h₂.symm) ∧
      ExactAt (kernel.map β γ g g' h₂.symm) δ ∧
      ExactAt δ (cokernel.map α β f f' h₁) ∧
      ExactAt (cokernel.map α β f f' h₁) (cokernel.map β γ g g' h₂)) ∧
    (Mono f → Mono (kernel.map α β f f' h₁.symm)) ∧
    (Epi g' → Epi (cokernel.map β γ g g' h₂)) :=
  ⟨existsUnique_connecting h₁ h₂ hA hB, fun δ hδ =>
    ⟨exact_kernel_middle h₁ h₂ hA, exact_kernel_right h₁ h₂ hB δ hδ hA.1,
      exact_cokernel_left h₁ h₂ hB δ hδ, exact_cokernel_middle h₁ h₂ hB⟩,
    fun _ => mono_first h₁, fun _ => epi_last h₂⟩

end Arche.Lessons.AbelianCategories.Snake
