import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-! `set.match.missing-set`: a map from a set to its subsets misses a subset. -/

namespace Arche.Lessons.Next.N8Sizes.MissingSet

open Function Cardinal

universe u

/-- The set `D_σ = {σ(x) : x ∈ X, σ(x) ∉ φ(x)}`. -/
def missing {X : Type u} (φ : X → Set X) (σ : X → X) : Set X :=
  {y | ∃ x, σ x = y ∧ σ x ∉ φ x}

/-- Step 1. The element `σ(x)` belongs to `D_σ` exactly if it does not belong to `φ(x)`. -/
lemma mem_missing {X : Type u} (φ : X → Set X) {σ : X → X} (hσ : Injective σ) (x : X) :
    σ x ∈ missing φ σ ↔ σ x ∉ φ x := by
  constructor
  · rintro ⟨y, hy, hn⟩
    obtain rfl := hσ hy
    exact hn
  · exact fun h => ⟨x, rfl, h⟩

/-- Step 1, part (b). -/
lemma part_b {X : Type u} (φ : X → Set X) {σ : X → X} (hσ : Injective σ) (x : X) :
    φ x ≠ missing φ σ := by
  intro h
  have := mem_missing φ hσ x
  rw [← h] at this
  exact iff_not_self this

/-- Step 2, part (a): part (b) for `σ(x) = x`. -/
lemma part_a {X : Type u} (φ : X → Set X) (x : X) : φ x ≠ {x | x ∉ φ x} := by
  have e : missing φ (fun x => x) = {x | x ∉ φ x} := by
    ext y
    constructor
    · rintro ⟨x, rfl, h⟩
      exact h
    · exact fun h => ⟨y, rfl, h⟩
  rw [← e]
  exact part_b φ (fun _ _ h => h) x

/-- Step 3. The map `x ↦ {x}` is injective. -/
lemma singleton_inj (X : Type u) : Injective (fun x : X => ({x} : Set X)) := by
  intro x y h
  have : x ∈ ({y} : Set X) := by
    rw [← show ({x} : Set X) = {y} from h]
    exact Set.mem_singleton x
  exact this

/-- Step 3. There is no bijection from `X` to the set of its subsets. -/
lemma no_bijection (X : Type u) : ¬ ∃ f : X → Set X, Bijective f := by
  rintro ⟨f, hf⟩
  obtain ⟨x, hx⟩ := hf.2 {x | x ∉ f x}
  exact part_a f x hx

/-- Step 3. `|X| < |𝒫(X)|`. -/
lemma smaller (X : Type u) : #X < #(Set X) := by
  refine lt_of_le_of_ne (mk_le_of_injective (singleton_inj X)) fun h => ?_
  obtain ⟨e⟩ := Cardinal.eq.mp h
  exact no_bijection X ⟨e, e.bijective⟩

/-- `set.match.missing-set.proof`. Parts (a), (b), (c), and no set is the largest. -/
theorem missing_set :
    (∀ (X : Type u) (φ : X → Set X), {x | x ∉ φ x} ∉ Set.range φ) ∧
    (∀ (X : Type u) (φ : X → Set X) (σ : X → X), Injective σ →
      {y | ∃ x, σ x = y ∧ σ x ∉ φ x} ∉ Set.range φ) ∧
    (∀ X : Type u, #X < #(Set X)) ∧
    ¬ ∃ X : Type u, ∀ Y : Type u, #Y ≤ #X := by
  refine ⟨?_, ?_, smaller, ?_⟩
  · rintro X φ ⟨x, hx⟩
    exact part_a φ x hx
  · rintro X φ σ hσ ⟨x, hx⟩
    exact part_b φ hσ x hx
  · rintro ⟨X, hX⟩
    exact (hX (Set X)).not_gt (smaller X)

/-- Remarks. The empty set, where `D = ∅` is missed, and the example with three elements
(here `0, 1, 2` instead of `1, 2, 3`). -/
theorem remarks :
    (∀ (X : Type u) [IsEmpty X] (φ : X → Set X), Set.range φ = ∅ ∧ {x | x ∉ φ x} = ∅) ∧
    {x : Fin 3 | x ∉ (![{0, 1}, ∅, {0, 2}] : Fin 3 → Set (Fin 3)) x} = {1} := by
  constructor
  · intro X _ φ
    exact ⟨Set.range_eq_empty φ, Set.eq_empty_of_isEmpty _⟩
  · ext x
    fin_cases x <;> simp

end Arche.Lessons.Next.N8Sizes.MissingSet
