import Arche.Lessons.Category.FunctionCategories

set_option autoImplicit false

namespace Arche.Developments.WhatDecides.Claim2

open CategoryTheory Arche.Lessons.Category.FunctionCategories

universe u

/-!
Certificate for the claim `m2` of `dev.cat.cancel.iso-criteria.what-decides`, stated in the section "What
is still missing for an isomorphism?".

`MonCat` is the category of monoids, and `positives` is the inclusion `i` of the positive integers `ℕ+` in
the positive rational numbers `PosRat`, both with multiplication. Mathlib's `f ≫ g` is the prose `g ∘ f`.
-/

/-- The positive rational number `1/2`. -/
def oneHalf : PosRat := ⟨1 / 2, by norm_num⟩

theorem half_two : oneHalf * positives 2 = 1 :=
  Subtype.ext (by change (1 / 2 : ℚ) * ((2 : ℕ) : ℚ) = 1; norm_num)

/-- There is no `r`: the number `r(1/2)` would be a positive integer with `r(1/2) · 2 = 1`. -/
theorem no_left (r : PosRat →* ℕ+) (h : r (positives 2) = 2) : False := by
  have e : r oneHalf * 2 = 1 := by rw [← h, ← map_mul, half_two, map_one]
  have := congrArg PNat.val e
  rw [PNat.mul_coe] at this
  change (r oneHalf : ℕ) * 2 = 1 at this
  omega

/-- The claim `m2`. The clauses on test monoids say again that `i` is monic and epic, for monoids in any
universe. -/
theorem certificate :
    (∀ n : ℕ+, (positives n : PosRat).1 = ((n : ℕ) : ℚ)) ∧
    Mono positives ∧ Epi positives ∧
    (¬ ∃ r : MonCat.of PosRat ⟶ MonCat.of ℕ+, positives ≫ r = 𝟙 _) ∧
    (¬ ∃ s : MonCat.of PosRat ⟶ MonCat.of ℕ+, s ≫ positives = 𝟙 _) ∧
    (∀ (M : Type u) [Monoid M] (a b : M →* ℕ+), (∀ x, positives (a x) = positives (b x)) → a = b) ∧
    (∀ (M : Type u) [Monoid M] (a b : PosRat →* M),
      (∀ n : ℕ+, a (positives n) = b (positives n)) → a = b) := by
  refine ⟨fun _ => rfl, unbalancedMonoids.1, unbalancedMonoids.2.1, ?_, ?_,
    fun M _ a b h => MonoidHom.ext fun x => positivesInjective (h x), fun M _ => positivesTest⟩
  · rintro ⟨r, h⟩
    exact no_left r.hom (ConcreteCategory.congr_hom h (2 : ℕ+))
  · rintro ⟨s, h⟩
    exact missesHalf (s.hom oneHalf) (ConcreteCategory.congr_hom h oneHalf)

end Arche.Developments.WhatDecides.Claim2
