import Arche.Lessons.First.W1Maps.Gluing

set_option autoImplicit false

namespace Arche.Developments.KnownInPieces.Claim1

/-!
Certificate for the claim `m1` of `dev.set.maps.by-parts.known-in-pieces`: a condition on single
points may be checked on the pieces, and injectivity may not. A piece is a subset `A i` of `X`, and
`(A i).domRestrict f` is the restriction of `f` to it.
-/

open Function

universe u v w

/-- The source `{1, 2}` of the example. -/
abbrev Two : Type := ({1, 2} : Set ℕ)

/-- The number `1` as an element of `{1, 2}`. -/
def one : Two := ⟨1, by simp⟩

/-- The number `2` as an element of `{1, 2}`. -/
def two : Two := ⟨2, by simp⟩

/-- Every point lies in a piece, and that piece checks it. -/
theorem pointwise {I : Type u} {X : Type v} {Y : Type w} {A : I → Set X}
    (hA : ⋃ i, A i = Set.univ) (P : X → Y → Prop) (f : X → Y) :
    (∀ x, P x (f x)) ↔ ∀ i, ∀ x : A i, P x ((A i).domRestrict f x) := by
  refine ⟨fun h i x => h x, fun h x => ?_⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hA ▸ Set.mem_univ x)
  exact h i ⟨x, hi⟩

/-- A map on a set with one element is injective, whatever it does. -/
theorem injective_on_point {X : Type v} {Y : Type w} (f : X → Y) (a : X) :
    Injective (({a} : Set X).domRestrict f) := by
  rintro ⟨x, rfl⟩ ⟨y, rfl⟩ _
  rfl

/-- The claim `m1`. -/
theorem certificate :
    -- a condition on single points, for a covering family with any index set
    (∀ (I : Type u) (X : Type v) (Y : Type w) (A : I → Set X), ⋃ i, A i = Set.univ →
      (∀ (P : X → Y → Prop) (f : X → Y),
        (∀ x, P x (f x)) ↔ ∀ i, ∀ x : A i, P x ((A i).domRestrict f x)) ∧
      -- in particular equality of two maps
      ∀ f g : X → Y, f = g ↔ ∀ i, (A i).domRestrict f = (A i).domRestrict g) ∧
    -- the pieces `{1}` and `{2}` cover `{1, 2}`
    ({one} ∪ {two} : Set Two) = Set.univ ∧
    -- every map on `{1, 2}` is injective on both, and it is not injective if its values are equal
    (∀ (Y : Type w) (f : Two → Y), Injective (({one} : Set Two).domRestrict f) ∧
      Injective (({two} : Set Two).domRestrict f) ∧ (f one = f two → ¬ Injective f)) ∧
    -- and there is a map with equal values
    ∃ f : Two → ℕ, f one = f two := by
  refine ⟨fun I X Y A hA => ⟨pointwise hA, fun f g => ?_⟩, ?_,
    fun Y f => ⟨injective_on_point f one, injective_on_point f two, fun e h => ?_⟩,
    fun _ => 0, rfl⟩
  · -- the condition is `f x = g x`
    rw [funext_iff, pointwise hA (fun x y => y = g x) f]
    exact forall_congr' fun i => funext_iff.symm
  · ext ⟨x, hx⟩
    rcases hx with rfl | rfl
    · simp [one]
    · simp [two]
  · exact absurd (congrArg Subtype.val (h e)) (by decide)

end Arche.Developments.KnownInPieces.Claim1
