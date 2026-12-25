import Arche.Lessons.First.W1Maps.InheritedQuotients

set_option autoImplicit false

namespace Arche.Developments.WhatAMapForgets.Claim2

/-!
Certificate for the claim `m2` of `dev.set.maps.quotient.what-a-map-forgets`: the difference test
for remainders, and the pause on the three laws. The remainder of `x` on division by `3` is `x % 3`,
and the first clause says that it is the remainder in the usual sense, also for negative `x`.
-/

open Arche.Lessons.First.W1Maps.InheritedQuotients

universe u

/-- The claim `m2`. -/
theorem certificate :
    -- the remainder is the only one of `0`, `1`, `2` that differs from `x` by a multiple of `3`
    (∀ x r : ℤ, x % 3 = r ↔ (r = 0 ∨ r = 1 ∨ r = 2) ∧ ∃ k, x = 3 * k + r) ∧
    -- the difference test
    (∀ x y : ℤ, x % 3 = y % 3 ↔ ∃ k, x - y = 3 * k) ∧
    -- "`x y` is odd" says that both are odd
    (∀ x y : ℤ, Odd (x * y) ↔ Odd x ∧ Odd y) ∧
    -- it is symmetric and transitive
    (∀ x y : ℤ, Odd (x * y) → Odd (y * x)) ∧
    (∀ x y z : ℤ, Odd (x * y) → Odd (y * z) → Odd (x * z)) ∧
    -- it is not reflexive: `2` is not related to itself, and is related to nothing
    ¬ Odd ((2 : ℤ) * 2) ∧ (∀ y : ℤ, ¬ Odd (2 * y) ∧ ¬ Odd (y * 2)) ∧
    -- what the argument proves, for every symmetric and transitive relation
    ∀ (X : Type u) (r : X → X → Prop), (∀ x y, r x y → r y x) →
      (∀ x y z, r x y → r y z → r x z) → ∀ x, (∃ y, r x y) → r x x := by
  have both : ∀ x y : ℤ, Odd (x * y) ↔ Odd x ∧ Odd y := fun _ _ => Int.odd_mul
  have two : ¬ Odd (2 : ℤ) := by decide
  refine ⟨fun x r => ⟨fun h => ⟨by omega, x / 3, by omega⟩, ?_⟩,
    fun x y => ⟨fun h => ⟨x / 3 - y / 3, by omega⟩, ?_⟩, both,
    fun x y h => (both y x).2 ((both x y).1 h).symm,
    fun x y z h k => (both x z).2 ⟨((both x y).1 h).1, ((both y z).1 k).2⟩,
    fun h => two ((both 2 2).1 h).1,
    fun y => ⟨fun h => two ((both 2 y).1 h).1, fun h => two ((both y 2).1 h).2⟩,
    fun X r s t => (reflexive_where_related s t).1⟩
  · rintro ⟨h, k, hk⟩
    omega
  · rintro ⟨k, hk⟩
    omega

end Arche.Developments.WhatAMapForgets.Claim2
