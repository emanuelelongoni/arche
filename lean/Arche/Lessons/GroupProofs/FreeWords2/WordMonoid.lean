import Arche.Lessons.GroupProofs.FreeWords1.Shared

/-! The monoid of words: each claim is read off from the letters in the places of a word. -/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.FreeWords2.WordMonoid

open FreeGroup FreeWords1.Shared

variable {A : Type*}

/-- The letter of `u v` in a place of `u`. -/
theorem place_left (u v : List A) {i : ℕ} (h : i < u.length) : (u ++ v)[i]? = u[i]? :=
  List.getElem?_append_left h

/-- The letter of `u v` in the place `ℓ(u) + i`. -/
theorem place_right (u v : List A) (i : ℕ) : (u ++ v)[u.length + i]? = v[i]? := by
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

/-- Both bracketings have the letters of `u`, then those of `v`, then those of `w`. -/
theorem assoc (u v w : List A) : (u ++ v) ++ w = u ++ (v ++ w) := by
  apply List.ext_getElem?
  intro i
  by_cases h₁ : i < u.length
  · rw [place_left _ _ (by rw [List.length_append]; omega), place_left _ _ h₁, place_left _ _ h₁]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp h₁)
  rw [place_right]
  by_cases h₂ : j < v.length
  · rw [place_left _ _ (by rw [List.length_append]; omega), place_right, place_left _ _ h₂]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp h₂)
  rw [place_right, ← Nat.add_assoc, ← List.length_append, place_right]

/-- Compare the letters in the places `ℓ(u) + i`. -/
theorem cancel_left {u v v' : List A} (h : u ++ v = u ++ v') : v = v' :=
  List.ext_getElem? fun i => by rw [← place_right u v i, h, place_right]

/-- The lengths of `v` and `v'` agree, and the first places of `v u` and `v' u` show their letters. -/
theorem cancel_right {u v v' : List A} (h : v ++ u = v' ++ u) : v = v' := by
  have l := congrArg List.length h
  rw [List.length_append, List.length_append] at l
  apply List.ext_getElem?
  intro i
  by_cases hi : i < v.length
  · rw [← place_left v u hi, h, place_left v' u (by omega)]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-- The words over `A` with concatenation. -/
abbrev wordMonoid (A : Type*) : Monoid (List A) where
  mul u v := u ++ v
  mul_assoc := assoc
  one := []
  one_mul _ := rfl
  mul_one := List.append_nil

/-- `grp.free.word-monoid.proof-compare-letters`.

1. The words over `A` form a monoid under concatenation, with the empty word as neutral element, and
the length is additive.
2. If `A` has two different letters, concatenation is not commutative.
3. The only invertible element is the empty word.
4. Words can be cancelled on both sides.
5. For words over the letters `x`, `x⁻¹` with `x` in `X`, whose formal inverse `invRev w` is `w`
reversed with every letter replaced by its inverse: `(uv)⁻¹ = v⁻¹ u⁻¹` and `(w⁻¹)⁻¹ = w`. -/
theorem word_monoid (A X : Type*) :
    ((∀ u v w : List A, (u ++ v) ++ w = u ++ (v ++ w)) ∧
      (∀ u : List A, [] ++ u = u ∧ u ++ [] = u) ∧
      (∀ u v : List A, (u ++ v).length = u.length + v.length) ∧
      (∀ u v : List A, (wordMonoid A).mul u v = u ++ v) ∧ (wordMonoid A).one = []) ∧
    ((∃ a b : A, a ≠ b) → ∃ u v : List A, u ++ v ≠ v ++ u) ∧
    (∀ u : List A, (letI := wordMonoid A; IsUnit u) ↔ u = []) ∧
    (∀ u v v' : List A, (u ++ v = u ++ v' → v = v') ∧ (v ++ u = v' ++ u → v = v')) ∧
    ((∀ w : List (X × Bool), invRev w = (w.map bar).reverse) ∧
      (∀ u v : List (X × Bool), invRev (u ++ v) = invRev v ++ invRev u) ∧
      ∀ w : List (X × Bool), invRev (invRev w) = w) := by
  refine ⟨⟨assoc, fun u => ⟨rfl, List.append_nil u⟩, fun _ _ => List.length_append,
    fun _ _ => rfl, rfl⟩, ?_, fun u => ⟨?_, ?_⟩, fun u v v' => ⟨cancel_left, cancel_right⟩,
    fun _ => rfl, fun u v => ?_, fun w => ?_⟩
  · rintro ⟨a, b, ne⟩
    refine ⟨[a], [b], fun h => ne ?_⟩
    have : ([a] ++ [b])[0]? = ([b] ++ [a])[0]? := by rw [h]
    simpa using this
  · let := wordMonoid A
    intro h
    obtain ⟨v, hv⟩ := h.exists_right_inv
    have l : (u ++ v).length = 0 := congrArg List.length hv
    rw [List.length_append] at l
    exact List.eq_nil_of_length_eq_zero (by omega)
  · let := wordMonoid A
    rintro rfl
    exact isUnit_one
  · change ((u ++ v).map bar).reverse = (v.map bar).reverse ++ (u.map bar).reverse
    rw [List.map_append, List.reverse_append]
  · change ((w.map bar).reverse.map bar).reverse = w
    rw [List.map_reverse, List.reverse_reverse, List.map_map]
    have : (bar ∘ bar : X × Bool → X × Bool) = id := funext bar_bar
    rw [this, List.map_id]

end Arche.Lessons.GroupProofs.FreeWords2.WordMonoid
