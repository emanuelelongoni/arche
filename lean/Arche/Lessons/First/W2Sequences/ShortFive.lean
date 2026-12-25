import Mathlib.Algebra.Exact.Basic
import Mathlib.Tactic

/-! # A map between two short exact sequences

The chase of `mod.sequences.short-five.proof`, arrow by arrow. -/

namespace Arche.Lessons.First.W2Sequences.ShortFive

open Function

variable {R : Type*} [Ring R]
variable {A B C A' B' C' : Type*}
variable [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
variable [AddCommGroup A'] [Module R A'] [AddCommGroup B'] [Module R B']
variable [AddCommGroup C'] [Module R C']
variable {f : A →ₗ[R] B} {g : B →ₗ[R] C} {f' : A' →ₗ[R] B'} {g' : B' →ₗ[R] C'}
variable {α : A →ₗ[R] A'} {β : B →ₗ[R] B'} {γ : C →ₗ[R] C'}

/-- Step 1: injective ends give an injective middle map. -/
theorem injective_middle (left : β ∘ₗ f = f' ∘ₗ α) (right : γ ∘ₗ g = g' ∘ₗ β)
    (exB : Exact f g) (hf' : Injective f') (hα : Injective α) (hγ : Injective γ) :
    Injective β := by
  rw [injective_iff_map_eq_zero]
  intro b hb
  -- Go right.
  have h1 : γ (g b) = 0 := by
    have h : γ (g b) = g' (β b) := LinearMap.congr_fun right b
    rw [h, hb, map_zero]
  have h2 : g b = 0 := hγ (h1.trans (map_zero γ).symm)
  -- Go left.
  obtain ⟨a, ha⟩ := (exB b).mp h2
  -- Go down.
  have h3 : f' (α a) = 0 := by
    have h : β (f a) = f' (α a) := LinearMap.congr_fun left a
    rw [← h, ha, hb]
  have h4 : α a = 0 := hf' (h3.trans (map_zero f').symm)
  have h5 : a = 0 := hα (h4.trans (map_zero α).symm)
  rw [← ha, h5, map_zero]

/-- Step 2: surjective ends give a surjective middle map. -/
theorem surjective_middle (left : β ∘ₗ f = f' ∘ₗ α) (right : γ ∘ₗ g = g' ∘ₗ β)
    (hg : Surjective g) (exB' : Exact f' g') (hα : Surjective α) (hγ : Surjective γ) :
    Surjective β := by
  intro b'
  -- Go right and up.
  obtain ⟨c, hc⟩ := hγ (g' b')
  obtain ⟨b, hb⟩ := hg c
  -- Compare.
  have h1 : g' (β b) = g' b' := by
    have h : γ (g b) = g' (β b) := LinearMap.congr_fun right b
    rw [← h, hb, hc]
  have h2 : g' (b' - β b) = 0 := by rw [map_sub, h1, sub_self]
  -- Correct.
  obtain ⟨a', ha'⟩ := (exB' _).mp h2
  obtain ⟨a, ha⟩ := hα a'
  have h3 : β (f a) = b' - β b := by
    have h : β (f a) = f' (α a) := LinearMap.congr_fun left a
    rw [h, ha, ha']
  exact ⟨b + f a, by rw [map_add, h3, add_sub_cancel]⟩

/-- `mod.sequences.short-five.proof`. Parts (a), (b), (c) for a commutative diagram with two short
exact rows. An isomorphism is a linear equivalence with the given underlying map. -/
theorem shortFive (left : β ∘ₗ f = f' ∘ₗ α) (right : γ ∘ₗ g = g' ∘ₗ β)
    (_hf : Injective f) (exB : Exact f g) (hg : Surjective g)
    (hf' : Injective f') (exB' : Exact f' g') (_hg' : Surjective g') :
    (Injective α → Injective γ → Injective β) ∧
    (Surjective α → Surjective γ → Surjective β) ∧
    ((∃ e : A ≃ₗ[R] A', e.toLinearMap = α) → (∃ e : C ≃ₗ[R] C', e.toLinearMap = γ) →
      ∃ e : B ≃ₗ[R] B', e.toLinearMap = β) := by
  have a := injective_middle (α := α) (γ := γ) left right exB hf'
  have b := surjective_middle (α := α) (γ := γ) left right hg exB'
  refine ⟨a, b, ?_⟩
  -- Step 3: both together.
  rintro ⟨e, rfl⟩ ⟨e', rfl⟩
  exact ⟨LinearEquiv.ofBijective β
    ⟨a e.injective e'.injective, b e.surjective e'.surjective⟩, LinearMap.ext fun _ => rfl⟩

end Arche.Lessons.First.W2Sequences.ShortFive
