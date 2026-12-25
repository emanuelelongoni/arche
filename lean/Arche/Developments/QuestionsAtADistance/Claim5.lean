import Mathlib.Data.Set.Image

set_option autoImplicit false

namespace Arche.Developments.QuestionsAtADistance.Claim5

/-!
Certificate for the claim `m5` of `dev.set.maps.there-and-back.questions-at-a-distance`, stated in
the problem "Between two complements". The complement `X \ A` is written `Aᶜ`.
-/

open Function

variable {X Y : Type*}

/-- Part 1. The inclusion fails for `A` exactly if some `y` is a value at a point outside `A` and
also at a point in `A`. -/
theorem sub_iff_injective (f : X → Y) : (∀ A : Set X, f '' Aᶜ ⊆ (f '' A)ᶜ) ↔ Injective f := by
  constructor
  · intro h x x' e
    by_contra ne
    exact h {x} ⟨x', fun e' => ne e'.symm, rfl⟩ ⟨x, rfl, e⟩
  · rintro hf A _ ⟨x, hx, rfl⟩ ⟨a, ha, e⟩
    exact hx (hf e ▸ ha)

/-- Part 2. For the converse take `A = X`. -/
theorem sup_iff_surjective (f : X → Y) : (∀ A : Set X, (f '' A)ᶜ ⊆ f '' Aᶜ) ↔ Surjective f := by
  constructor
  · intro h y
    by_contra hy
    obtain ⟨x, hx, _⟩ := h Set.univ (show y ∉ f '' Set.univ from fun ⟨x, _, e⟩ => hy ⟨x, e⟩)
    exact hx trivial
  · intro hf A y hy
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨x, fun hx => hy ⟨x, hx, rfl⟩, rfl⟩

/-- Too many and too few at once. Both points go to `0`, and `A` has one of them. Then `f (X \ A)` is
`{0}` and the complement of `f A` is `{1}`, so neither contains the other. -/
theorem both_at_once : ∃ (f : Fin 2 → Fin 2) (A : Set (Fin 2)),
    ¬ f '' Aᶜ ⊆ (f '' A)ᶜ ∧ ¬ (f '' A)ᶜ ⊆ f '' Aᶜ := by
  have ne : (0 : Fin 2) ≠ 1 := by decide
  refine ⟨fun _ => 0, {0}, fun h => ?_, fun h => ?_⟩
  · exact h ⟨1, ne.symm, rfl⟩ ⟨0, rfl, rfl⟩
  · obtain ⟨_, _, e⟩ := h (show (1 : Fin 2) ∉ _ from fun ⟨_, _, e⟩ => ne e)
    exact ne e

/-- The claim `m5`, and an example for the sentence before it, that the complement of `f A` may have too
many elements and too few at once. -/
theorem certificate (X Y : Type*) (f : X → Y) :
    ((∀ A : Set X, f '' Aᶜ ⊆ (f '' A)ᶜ) ↔ Injective f) ∧
    ((∀ A : Set X, (f '' A)ᶜ ⊆ f '' Aᶜ) ↔ Surjective f) ∧
    ((∀ A : Set X, f '' Aᶜ = (f '' A)ᶜ) ↔ Bijective f) ∧
    -- for every map, the values that are not taken on `A` are taken outside `A`
    (∀ A : Set X, Set.range f \ f '' A ⊆ f '' Aᶜ) ∧
    -- for some map and some `A`, neither of the two sets contains the other
    ∃ (g : Fin 2 → Fin 2) (A : Set (Fin 2)),
      ¬ g '' Aᶜ ⊆ (g '' A)ᶜ ∧ ¬ (g '' A)ᶜ ⊆ g '' Aᶜ := by
  refine ⟨sub_iff_injective f, sup_iff_surjective f, ⟨fun h => ?_, fun h A => ?_⟩, ?_, both_at_once⟩
  · exact ⟨(sub_iff_injective f).1 fun A => (h A).subset,
      (sup_iff_surjective f).1 fun A => (h A).symm.subset⟩
  · exact Set.Subset.antisymm ((sub_iff_injective f).2 h.1 A) ((sup_iff_surjective f).2 h.2 A)
  · rintro A _ ⟨⟨x, rfl⟩, hy⟩
    exact ⟨x, fun hx => hy ⟨x, hx, rfl⟩, rfl⟩

end Arche.Developments.QuestionsAtADistance.Claim5
