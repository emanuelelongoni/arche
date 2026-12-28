import Arche.Lessons.Category.CancelRules
import Mathlib.Algebra.Ring.NegOnePow

set_option autoImplicit false

namespace Arche.Developments.WhatDecides.Claim3

open CategoryTheory Arche.Lessons.Category.CancelRules

universe u

/-!
Certificate for the claim `m3` of `dev.cat.cancel.iso-criteria.what-decides`, the answer to "The even
numbers".

`AddGrpCat` is the category of groups, written with `+`, and `multiples 2` is the inclusion `i` of the
subgroup of the multiples of `2` in the integers. `ℤˣ` is the group of `1` and `-1` with multiplication,
and `Additive ℤˣ` is the same group written with `+`. Mathlib's `f ≫ g` is the prose `g ∘ f`.
-/

/-- The homomorphism that sends every integer to `1`. -/
def blue : AddGrpCat.of ℤ ⟶ AddGrpCat.of (Additive ℤˣ) := AddGrpCat.ofHom 0

/-- The homomorphism that sends `n` to `(-1) ^ n`. -/
def paint : AddGrpCat.of ℤ ⟶ AddGrpCat.of (Additive ℤˣ) :=
  AddGrpCat.ofHom (AddMonoidHom.mk' (fun n => Additive.ofMul n.negOnePow) fun m n =>
    congrArg Additive.ofMul (Int.negOnePow_add m n))

/-- The claim `m3`. -/
theorem certificate :
    -- the group of even integers
    (∀ x : ℤ, x ∈ AddSubgroup.zmultiples (2 : ℤ) ↔ Even x) ∧
    (∀ x, multiples 2 x = x.1) ∧
    -- monic, in the category and for test groups in any universe
    Mono (multiples 2) ∧
    (∀ (G : Type u) [AddGroup G] (g h : G →+ AddSubgroup.zmultiples (2 : ℤ)),
      (∀ x, multiples 2 (g x) = multiples 2 (h x)) → g = h) ∧
    -- nothing undoes it
    (¬ ∃ r : AddGrpCat.of ℤ ⟶ AddGrpCat.of (AddSubgroup.zmultiples (2 : ℤ)),
      multiples 2 ≫ r = 𝟙 _) ∧
    -- and it undoes nothing: there is no `s` with `i ∘ s = 1`
    (¬ ∃ s : AddGrpCat.of ℤ ⟶ AddGrpCat.of (AddSubgroup.zmultiples (2 : ℤ)),
      s ≫ multiples 2 = 𝟙 _) ∧
    -- not epic, by the two homomorphisms of the text
    ¬ Epi (multiples 2) ∧
    (∀ e : ℤˣ, e = 1 ∨ e = -1) ∧
    (∀ n : ℤ, blue n = Additive.ofMul (1 : ℤˣ) ∧ paint n = Additive.ofMul ((-1 : ℤˣ) ^ n)) ∧
    (∀ n : ℤ, (Even n → paint n = Additive.ofMul (1 : ℤˣ)) ∧
      (Odd n → paint n = Additive.ofMul (-1 : ℤˣ))) ∧
    multiples 2 ≫ blue = multiples 2 ≫ paint ∧ blue ≠ paint := by
  have even (x : ℤ) : x ∈ AddSubgroup.zmultiples (2 : ℤ) ↔ Even x := by
    rw [Int.mem_zmultiples_iff, even_iff_two_dvd]
  have same : multiples 2 ≫ blue = multiples 2 ≫ paint := by
    apply ConcreteCategory.hom_ext
    intro x
    exact (congrArg Additive.ofMul (Int.negOnePow_even x.1 ((even _).1 x.2))).symm
  have ne : blue ≠ paint := by
    intro h
    have : (1 : ℤˣ) = -1 := congrArg Additive.toMul (ConcreteCategory.congr_hom h (1 : ℤ))
    exact absurd this (by decide)
  -- `i (s 1)` is even, and it would be `1`
  have noSection : ¬ ∃ s : AddGrpCat.of ℤ ⟶ AddGrpCat.of (AddSubgroup.zmultiples (2 : ℤ)),
      s ≫ multiples 2 = 𝟙 _ := by
    rintro ⟨s, right⟩
    have fixed : multiples 2 (s.hom (1 : ℤ)) = (1 : ℤ) := ConcreteCategory.congr_hom right (1 : ℤ)
    have h : Even (1 : ℤ) := fixed ▸ (even _).1 (s.hom (1 : ℤ)).2
    exact absurd h (by decide)
  exact ⟨even, fun _ => rfl, multiplesMonic 2, fun G _ => multiplesTest 2, evenIntegers.{0}.2.1,
    noSection,
    fun h => ne (h.left_cancellation _ _ same), Int.units_eq_one_or, fun _ => ⟨rfl, rfl⟩,
    fun n => ⟨fun h => congrArg Additive.ofMul (Int.negOnePow_even n h),
      fun h => congrArg Additive.ofMul (Int.negOnePow_odd n h)⟩, same, ne⟩

end Arche.Developments.WhatDecides.Claim3
