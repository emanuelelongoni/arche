import Arche.Lessons.Next.N6Sides.Surely

/-!
Image, inverse image and a third map for a function `r : X → Y`, and the question when there is a
fourth.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N6Sides.SurelyString

open Surely

universe u v

variable {X : Type u} {Y : Type v}

/-- `H(A)`: the set of all `y` such that every `x` with `r x = y` lies in `A`. -/
def H (r : X → Y) (A : Set X) : Set Y := {y | ∀ x, r x = y → x ∈ A}

/-- Step 1. Both sides say that `r x ∈ B` for all `x ∈ A`. -/
theorem first (r : X → Y) (A : Set X) (B : Set Y) : r '' A ⊆ B ↔ A ⊆ r ⁻¹' B :=
  ⟨fun h x hx => h ⟨x, hx, rfl⟩, fun h _ ⟨_, hx, e⟩ => e ▸ h hx⟩

/-- Step 1. Both sides say that `r x ∈ B` implies `x ∈ A`. -/
theorem second (r : X → Y) (A : Set X) (B : Set Y) : r ⁻¹' B ⊆ A ↔ B ⊆ H r A :=
  ⟨fun h _ hy _ e => h (show r _ ∈ B from e ▸ hy), fun h x hx => h hx x rfl⟩

/-- Step 2. The relation from `Y` to `X` in which `y` is related to `x` if `r x = y`. -/
def back (r : X → Y) : Y → X → Prop := fun y x => r x = y

/-- Step 2. `H` is the map `□` for this relation. -/
theorem H_eq_box (r : X → Y) (A : Set X) : H r A = box (back r) A := rfl

/-- Step 3. For each `y` there is exactly one `x` with `r x = y` if and only if `r` is bijective. -/
theorem one_each (r : X → Y) : (∀ y, ∃! x, back r y x) ↔ Function.Bijective r :=
  (Function.bijective_iff_existsUnique r).symm

/-- Step 3. There is such a map `J` if and only if `r` is bijective, by the theorem on relations. -/
theorem exists_iff (r : X → Y) :
    (∃ J : Set Y → Set X, ∀ A B, H r A ⊆ B ↔ A ⊆ J B) ↔ Function.Bijective r := by
  have law : (∀ y, ∃! x, back r y x) ↔
      ∃ J : Set Y → Set X, ∀ B A, box (back r) A ⊆ B ↔ A ⊆ J B := (surely (back r)).2.out 1 3
  rw [← one_each, law]
  exact ⟨fun ⟨J, h⟩ => ⟨J, fun B A => h A B⟩, fun ⟨J, h⟩ => ⟨J, fun A B => h B A⟩⟩

/-- Step 3. If `r` is bijective, then `H(A) = r[A]`. -/
theorem H_eq_image {r : X → Y} (hr : Function.Bijective r) (A : Set X) : H r A = r '' A := by
  ext y
  obtain ⟨x, rfl⟩ := hr.2 y
  exact ⟨fun h => ⟨x, h x rfl, rfl⟩, fun ⟨_, hx, e⟩ _ e' => hr.1 (e.trans e'.symm) ▸ hx⟩

/-- Step 3. There is at most one such map, since `x ∈ J(B)` if and only if `H({x}) ⊆ B`. -/
theorem at_most_one {r : X → Y} {J J' : Set Y → Set X} (h : ∀ A B, H r A ⊆ B ↔ A ⊆ J B)
    (h' : ∀ A B, H r A ⊆ B ↔ A ⊆ J' B) : J = J' := by
  funext B
  ext x
  rw [← Set.singleton_subset_iff, ← h, h', Set.singleton_subset_iff]

/-- `x.cat.sides.string-of-sets.solution`. (a) `r[A] ⊆ B ↔ A ⊆ r⁻¹[B]` and `r⁻¹[B] ⊆ A ↔ B ⊆ H(A)`.
(b) There is a map `J` with `H(A) ⊆ B ↔ A ⊆ J(B)` exactly if `r` is bijective; then `H(A) = r[A]`, and
`B ↦ r⁻¹[B]` is the one and only such map. -/
theorem stringOfSets (r : X → Y) :
    ((∀ A B, r '' A ⊆ B ↔ A ⊆ r ⁻¹' B) ∧
      ∀ (A : Set X) (B : Set Y), r ⁻¹' B ⊆ A ↔ B ⊆ {y | ∀ x, r x = y → x ∈ A}) ∧
    ((∃ J : Set Y → Set X, ∀ A B, {y | ∀ x, r x = y → x ∈ A} ⊆ B ↔ A ⊆ J B) ↔
      Function.Bijective r) ∧
    (Function.Bijective r → (∀ A : Set X, {y | ∀ x, r x = y → x ∈ A} = r '' A) ∧
      ∀ J : Set Y → Set X, (∀ A B, {y | ∀ x, r x = y → x ∈ A} ⊆ B ↔ A ⊆ J B) ↔
        J = fun B => r ⁻¹' B) := by
  refine ⟨⟨first r, second r⟩, exists_iff r, fun hr => ⟨H_eq_image hr, fun J => ?_⟩⟩
  have works : ∀ A B, H r A ⊆ B ↔ A ⊆ r ⁻¹' B := fun A B => by rw [H_eq_image hr, first]
  exact ⟨fun h => at_most_one h works, fun e => e ▸ works⟩

end Arche.Lessons.Next.N6Sides.SurelyString
