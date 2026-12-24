import Arche.Lessons.Rings.Splitting
import Mathlib.Data.ZMod.Basic
import Mathlib.SetTheory.Cardinal.Finite

set_option autoImplicit false

namespace Arche.Developments.RingSplittingIdempotentOneElement.Claim1
open Arche.RingSplitting

/-!
Certificate for the claim `m1` of `dev.ring.splitting.idempotent.one-element`, stated in the opening
and in the section "From one element to a product".

`Arche.RingSplitting.part e` is the set `Re`. The idempotent `e` is not assumed to be central. That a
map takes each of its values equally often is stated by bijections between the sets of elements with a
given value, so it also has a meaning for infinite rings. As in the text, `|R| = |Re| * |Rf|` comes
from these sets, and not from the isomorphism `r ↦ (re, rf)`.
-/

universe u

variable {R : Type u} [Ring R]

/-- If `re = 0`, then `r = rf`, and `(rf)e = r(e - e²) = 0`. -/
theorem kernel {e : R} (ee : e * e = e) (r : R) : r * e = 0 ↔ r ∈ part (1 - e) := by
  constructor
  · intro h
    exact ⟨r, by rw [mul_sub, mul_one, h, sub_zero]⟩
  · rintro ⟨s, rfl⟩
    rw [mul_assoc, sub_mul, one_mul, ee, sub_self, mul_zero]

/-- The elements with the same value as `a` are the sums `k + a` with `k` in the kernel `Rf`. -/
def fibre {e : R} (ee : e * e = e) (a : R) : {r : R // r * e = a * e} ≃ part (1 - e) where
  toFun r := ⟨r.val - a, (kernel ee _).mp (by rw [sub_mul, r.property, sub_self])⟩
  invFun k := ⟨k.val + a, by rw [add_mul, (kernel ee _).mpr k.property, zero_add]⟩
  left_inv r := Subtype.ext (sub_add_cancel r.val a)
  right_inv k := Subtype.ext (add_sub_cancel_right k.val a)

/-- Every value `re` is taken `|Rf|` times. -/
theorem count {e : R} (ee : e * e = e) (y : R) (hy : y ∈ part e) :
    Nonempty ({r : R // r * e = y} ≃ part (1 - e)) := by
  obtain ⟨a, rfl⟩ := hy
  exact ⟨fibre ee a⟩

/-- Sort the elements of `R` by their value: `|Re|` values, and each is taken `|Rf|` times. -/
theorem card {e : R} (ee : e * e = e) :
    Nat.card R = Nat.card (part e) * Nat.card (part (1 - e)) := by
  have sorted : (Σ y : part e, {r : R // r * e = y.val}) ≃ R :=
    { toFun := fun p => p.2.val
      invFun := fun r => ⟨⟨r * e, r, rfl⟩, r, rfl⟩
      left_inv := by
        rintro ⟨⟨y, hy⟩, r, h⟩
        obtain rfl : r * e = y := h
        rfl
      right_inv := fun _ => rfl }
  have equal : (Σ y : part e, {r : R // r * e = y.val}) ≃ part e × part (1 - e) :=
    (Equiv.sigmaCongrRight fun y : part e => (count ee y.val y.property).some).trans
      (Equiv.sigmaEquivProd _ _)
  rw [← Nat.card_prod]
  exact Nat.card_congr (sorted.symm.trans equal)

/-- In `ℤ/6` we have `3r + 4r = 7r = r`. -/
theorem together (r : ZMod 6) : 3 * r + 4 * r = r := by
  rw [← add_mul, show (3 + 4 : ZMod 6) = 1 from rfl, one_mul]

/-- `(3r)(3s) = 9rs`, and `9 = 3` in `ℤ/6`; `(4r)(4s) = 16rs`, and `16 = 4`. -/
theorem parts (r s : ZMod 6) :
    3 * r * (3 * s) = 3 * (r * s) ∧ 4 * r * (4 * s) = 4 * (r * s) := by
  constructor
  · rw [mul_mul_mul_comm, show (3 * 3 : ZMod 6) = 3 from rfl]
  · rw [mul_mul_mul_comm, show (4 * 4 : ZMod 6) = 4 from rfl]

/-- The claim `m1`. -/
theorem certificate :
    -- `r ↦ 3r` on `ℤ/6`: the values are `0` and `3`, three times each
    (Set.range (fun r : ZMod 6 => 3 * r) = {0, 3} ∧
      Nat.card {r : ZMod 6 // 3 * r = 0} = 3 ∧ Nat.card {r : ZMod 6 // 3 * r = 3} = 3) ∧
    -- `r ↦ 4r` on `ℤ/6`: the values are `0`, `2` and `4`, twice each
    (Set.range (fun r : ZMod 6 => 4 * r) = {0, 2, 4} ∧
      Nat.card {r : ZMod 6 // 4 * r = 0} = 2 ∧ Nat.card {r : ZMod 6 // 4 * r = 2} = 2 ∧
      Nat.card {r : ZMod 6 // 4 * r = 4} = 2) ∧
    -- both values together determine `r`
    (∀ r s : ZMod 6, 3 * r = 3 * s → 4 * r = 4 * s → r = s) ∧
    -- the parts of a product are the products of the parts
    (∀ r s : ZMod 6, 3 * r * (3 * s) = 3 * (r * s) ∧ 4 * r * (4 * s) = 4 * (r * s)) ∧
    -- any ring and any idempotent `e`, with `f = 1 - e`
    (∀ (R : Type u) [Ring R] (e : R), e * e = e →
      (1 - e) * (1 - e) = 1 - e ∧
      (∀ r s : R, (r + s) * e = r * e + s * e) ∧
      (∀ r : R, r * e = 0 ↔ r ∈ part (1 - e)) ∧
      Set.range (fun r : R => r * e) = part e ∧
      (∀ y ∈ Set.range (fun r : R => r * e), ∀ z ∈ Set.range (fun r : R => r * e),
        Nonempty ({r : R // r * e = y} ≃ {r : R // r * e = z})) ∧
      (Finite R → Nat.card R = Nat.card (part e) * Nat.card (part (1 - e)))) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, fun r s h3 h4 => ?_, parts, fun R _ e ee =>
    ⟨(complement ee).ff, fun r s => add_mul r s e, kernel ee, rfl, fun y hy z hz => ?_,
      fun _ => card ee⟩⟩
  · ext x
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    revert x
    decide
  · rw [Nat.card_eq_fintype_card]; decide
  · rw [Nat.card_eq_fintype_card]; decide
  · ext x
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    revert x
    decide
  · rw [Nat.card_eq_fintype_card]; decide
  · rw [Nat.card_eq_fintype_card]; decide
  · rw [Nat.card_eq_fintype_card]; decide
  · rw [← together r, h3, h4, together s]
  · exact ⟨(count ee y hy).some.trans (count ee z hz).some.symm⟩

end Arche.Developments.RingSplittingIdempotentOneElement.Claim1
