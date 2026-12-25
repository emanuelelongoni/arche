import Arche.Lessons.Next.N1Cancel.Corner

set_option autoImplicit false

namespace Arche.Developments.SixIsOne.Claim3

/-!
Certificate for the claim `m3` of `dev.ring.cancel.corner.six-is-one`, stated in the box
"The parts that have a one of their own". The lemmas on `eRe` are those of the atom
`ring.cancel.corner.proof`.
-/

open Arche.Lessons.Next.N1Cancel.Corner

/-- The subset `S` is closed under sums, negatives and products. -/
def Closed {R : Type*} [Ring R] (S : Set R) : Prop :=
  (∀ x ∈ S, ∀ y ∈ S, x + y ∈ S) ∧ (∀ x ∈ S, -x ∈ S) ∧ ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S

/-- The element `e` is a one of `S`: it lies in `S` and `es = s = se` for all `s` in `S`. -/
def IsOneOf {R : Type*} [Ring R] (S : Set R) (e : R) : Prop :=
  e ∈ S ∧ ∀ s ∈ S, e * s = s ∧ s * e = s

/-- A closed subset with an element is a part in the sense of Mathlib's `NonUnitalSubring`. -/
def part {R : Type*} [Ring R] (S : Set R) (h : Closed S) (e : R) (he : e ∈ S) :
    NonUnitalSubring R where
  carrier := S
  zero_mem' := by simpa using h.1 e he (-e) (h.2.1 e he)
  add_mem' {x y} hx hy := h.1 x hx y hy
  neg_mem' {x} hx := h.2.1 x hx
  mul_mem' {x y} hx hy := h.2.2 x hx y hy

/-- The claim `m3`. -/
theorem certificate :
    -- (a) for `e² = e`, in any ring
    (∀ (R : Type*) [Ring R] (e : R) (he : e ^ 2 = e),
      {s : R | ∃ r, s = e * r * e} = {s | e * s = s ∧ s * e = s} ∧
      Closed {s : R | ∃ r, s = e * r * e} ∧ IsOneOf {s : R | ∃ r, s = e * r * e} e ∧
      -- with the operations of `R` the set is a ring with the one `e`
      (corner e he : Set R) = {s | ∃ r, s = e * r * e} ∧
      ∃ i : Ring (corner e he),
        (∀ s t : corner e he, ((i.add s t : corner e he) : R) = s + t) ∧
        (∀ s t : corner e he, ((i.mul s t : corner e he) : R) = s * t) ∧
        (∀ s : corner e he, ((i.neg s : corner e he) : R) = -s) ∧
        ((i.zero : corner e he) : R) = 0 ∧ ((i.one : corner e he) : R) = e) ∧
    -- (b) a part with the one `e`
    (∀ (R : Type*) [Ring R] (S : Set R) (e : R), Closed S → IsOneOf S e →
      e ^ 2 = e ∧ S ⊆ {s | ∃ r, s = e * r * e}) ∧
    -- (c) the same in an integral domain
    (∀ (R : Type*) [CommRing R] [IsDomain R] (S : Set R) (e : R), Closed S → IsOneOf S e →
      S = {0} ∨ e = 1) := by
  refine ⟨fun R _ e he => ?_, fun R _ S e hS h => ?_, fun R _ _ S e hS h =>
    part_domain (part S hS e h.1) h.1 h.2⟩
  · refine ⟨Set.ext (corner_iff he), ⟨fun x hx y hy => (corner e he).add_mem hx hy,
      fun x hx => (corner e he).neg_mem hx,
      fun x hx y hy => (corner e he).mul_mem hx hy⟩, ⟨self_mem he, fun s hs => (corner_iff he s).mp hs⟩, rfl,
      cornerRing e he, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, rfl, rfl⟩
  · obtain ⟨he, hle⟩ := part_le (part S hS e h.1) h.1 h.2
    exact ⟨he, hle⟩

end Arche.Developments.SixIsOne.Claim3
