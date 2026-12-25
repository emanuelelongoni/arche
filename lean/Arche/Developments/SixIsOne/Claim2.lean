import Mathlib.Algebra.Ring.Subring.Defs

set_option autoImplicit false

namespace Arche.Developments.SixIsOne.Claim2

/-!
Certificate for the claim `m2` of `dev.ring.cancel.corner.six-is-one`, stated in the box
"How to recognise a subring".

`Subring R` is Mathlib's type of the subsets that contain `0` and the `1` of `R` and are closed under
sums, negatives and products.
-/

/-- The claim `m2`, for every ring, commutative or not. -/
theorem certificate (R : Type*) [Ring R] (S : Set R) :
    (∃ T : Subring R, (T : Set R) = S) ↔
      1 ∈ S ∧ ∀ x ∈ S, ∀ y ∈ S, x - y ∈ S ∧ x * y ∈ S := by
  constructor
  · rintro ⟨T, rfl⟩
    exact ⟨T.one_mem, fun x hx y hy => ⟨T.sub_mem hx hy, T.mul_mem hx hy⟩⟩
  · rintro ⟨h1, h⟩
    have h0 : (0 : R) ∈ S := by simpa using (h 1 h1 1 h1).1
    have hneg : ∀ y ∈ S, -y ∈ S := fun y hy => by simpa using (h 0 h0 y hy).1
    exact ⟨{ carrier := S
             one_mem' := h1
             zero_mem' := h0
             mul_mem' := fun {x y} hx hy => (h x hx y hy).2
             add_mem' := fun {x y} hx hy => by simpa using (h x hx (-y) (hneg y hy)).1
             neg_mem' := fun {x} hx => hneg x hx }, rfl⟩

end Arche.Developments.SixIsOne.Claim2
