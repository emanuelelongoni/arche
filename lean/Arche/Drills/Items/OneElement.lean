import Mathlib.Algebra.Quaternion
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.OneElement

/-!
Certificates for the drills of `library/drills/dev.ring.splitting.idempotent.one-element.yaml`.
Rings have a `1` and need not be commutative.
-/

/-- `new-idempotents-from-old`: in every ring, if `e² = e`, `g² = g` and `eg = ge`, then `1 - e`, `eg`
and `e + g - eg` are equal to their squares, and the last one is `1 - (1 - e)(1 - g)`. For `e + g` and
`e - g` this fails in the integers, with `e = g = 1` and with `e = 0`, `g = 1`. -/
theorem new_idempotents_from_old :
    (∀ {R : Type*} [Ring R] (e g : R), e ^ 2 = e → g ^ 2 = g → e * g = g * e →
      (1 - e) ^ 2 = 1 - e ∧ (e * g) ^ 2 = e * g ∧
      (e + g - e * g) ^ 2 = e + g - e * g ∧ 1 - (1 - e) * (1 - g) = e + g - e * g) ∧
    ((1 : ℤ) ^ 2 = 1 ∧ (1 : ℤ) * 1 = 1 * 1 ∧ ((1 : ℤ) + 1) ^ 2 ≠ 1 + 1) ∧
    ((0 : ℤ) ^ 2 = 0 ∧ (1 : ℤ) ^ 2 = 1 ∧ (0 : ℤ) * 1 = 1 * 0 ∧
      (0 : ℤ) - 1 = -1 ∧ ((0 : ℤ) - 1) ^ 2 = 1 ∧ ((0 : ℤ) - 1) ^ 2 ≠ 0 - 1) := by
  refine ⟨?_, by norm_num, by norm_num⟩
  intro R _ e g he hg hc
  have he' : IsIdempotentElem e := (pow_two e).symm.trans he
  have hg' : IsIdempotentElem g := (pow_two g).symm.trans hg
  have key : 1 - (1 - e) * (1 - g) = e + g - e * g := by noncomm_ring
  have hc' : Commute (1 - e) (1 - g) :=
    ((Commute.one_left _).sub_left ((Commute.one_right e).sub_right hc))
  refine ⟨?_, ?_, ?_, key⟩
  · rw [pow_two]; exact he'.one_sub
  · rw [pow_two]; exact he'.mul_of_commute hc hg'
  · rw [← key, pow_two]
    exact (he'.one_sub.mul_of_commute hc' hg'.one_sub).one_sub

/-- `parts-and-back`: modulo `30`, the elements `6` and `25` are equal to their squares and have the sum
`1`. The parts of `17` are `12` and `5`, with the sum `17`. The only `r` with `6r = 18` and `25r = 20` is
`8`, which is `18 + 20`. The numbers `12`, `5`, `8` are the only ones from `0` to `29` in their classes. -/
theorem parts_and_back :
    ((6 : ZMod 30) ^ 2 = 6 ∧ (25 : ZMod 30) ^ 2 = 25 ∧ (6 : ZMod 30) + 25 = 1) ∧
    (∀ n : ℕ, n < 30 → ((n : ZMod 30) = 17 * 6 ↔ n = 12)) ∧
    (∀ n : ℕ, n < 30 → ((n : ZMod 30) = 17 * 25 ↔ n = 5)) ∧
    (∀ n : ℕ, n < 30 → ((n : ZMod 30) * 6 = 18 ∧ (n : ZMod 30) * 25 = 20 ↔ n = 8)) ∧
    (12 : ZMod 30) + 5 = 17 ∧ (18 : ZMod 30) + 20 = 8 := by
  decide

/-- `only-four-idempotents`: let `R` be any ring in which the elements equal to their squares are
`0`, `1`, `e`, `1 - e`, and let these be four different elements. Then `e` commutes with every `r`. The
steps are those of the explanation, with `f = 1 - e`: the elements `e + erf` and `e + fre` are equal to
their squares and to `e`, so `erf = 0` and `fre = 0`, and `er = ere = re`. -/
theorem only_four_idempotents {R : Type*} [Ring R] (e : R)
    (h : {x : R | x ^ 2 = x} = {0, 1, e, 1 - e}) (h4 : {x : R | x ^ 2 = x}.ncard = 4) (r : R) :
    (e + e * r * (1 - e)) ^ 2 = e + e * r * (1 - e) ∧
    (e + (1 - e) * r * e) ^ 2 = e + (1 - e) * r * e ∧
    e * r * (1 - e) = 0 ∧ (1 - e) * r * e = 0 ∧
    e * r = e * r * e ∧ r * e = e * r * e ∧ e * r = r * e := by
  have two : ∀ a b : R, ({a, b} : Set R).ncard ≤ 2 := fun a b => by
    simpa using Set.ncard_insert_le a ({b} : Set R)
  have he0 : e ≠ 0 := by
    rintro rfl
    have : ({0, 1, 0, 1 - 0} : Set R) = {0, 1} := by ext x; simp
    rw [h, this] at h4
    have := two 0 1
    omega
  have he1 : e ≠ 1 := by
    rintro rfl
    have : ({0, 1, 1, 1 - 1} : Set R) = {0, 1} := by ext x; simp; tauto
    rw [h, this] at h4
    have := two 0 1
    omega
  have he : e * e = e := by
    have : e ∈ {x : R | x ^ 2 = x} := by rw [h]; simp
    rw [← pow_two]; exact this
  have ef : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he, sub_self]
  have fe : (1 - e) * e = 0 := by rw [sub_mul, one_mul, he, sub_self]
  have hu : (e + e * r * (1 - e)) ^ 2 = e + e * r * (1 - e) := by
    calc _ = e * e + (e * e) * r * (1 - e) + e * r * ((1 - e) * e)
          + e * r * ((1 - e) * e) * r * (1 - e) := by noncomm_ring
      _ = _ := by rw [he, fe]; simp
  have hv : (e + (1 - e) * r * e) ^ 2 = e + (1 - e) * r * e := by
    calc _ = e * e + (e * (1 - e)) * r * e + (1 - e) * r * (e * e)
          + (1 - e) * r * (e * (1 - e)) * r * e := by noncomm_ring
      _ = _ := by rw [he, ef]; simp
  -- `ue = e` and `eu = u`
  have ue : (e + e * r * (1 - e)) * e = e := by rw [add_mul, mul_assoc _ _ e, fe, he]; simp
  have eu : e * (e + e * r * (1 - e)) = e + e * r * (1 - e) := by
    simp only [mul_add, ← mul_assoc, he]
  have ev : e * (e + (1 - e) * r * e) = e := by
    simp only [mul_add, ← mul_assoc, he, ef]; simp
  have ve : (e + (1 - e) * r * e) * e = e + (1 - e) * r * e := by
    rw [add_mul, mul_assoc _ e e, he]
  have a1 : e * r * (1 - e) = 0 := by
    have hm : e + e * r * (1 - e) ∈ ({0, 1, e, 1 - e} : Set R) := h ▸ hu
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    rcases hm with hm | hm | hm | hm
    · rw [hm, zero_mul] at ue; exact absurd ue.symm he0
    · rw [hm, mul_one] at eu; exact absurd eu he1
    · exact left_eq_add.1 hm.symm
    · rw [hm, ef] at eu; exact absurd (sub_eq_zero.1 eu.symm).symm he1
  have a2 : (1 - e) * r * e = 0 := by
    have hm : e + (1 - e) * r * e ∈ ({0, 1, e, 1 - e} : Set R) := h ▸ hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    rcases hm with hm | hm | hm | hm
    · rw [hm, mul_zero] at ev; exact absurd ev.symm he0
    · rw [hm, one_mul] at ve; exact absurd ve he1
    · exact left_eq_add.1 hm.symm
    · rw [hm, fe] at ve; exact absurd (sub_eq_zero.1 ve.symm).symm he1
  have b1 : e * r = e * r * e := by
    rw [mul_sub, mul_one] at a1; exact sub_eq_zero.1 a1
  have b2 : r * e = e * r * e := by
    rw [sub_mul, one_mul, sub_mul] at a2; exact sub_eq_zero.1 a2
  exact ⟨hu, hv, a1, a2, b1, b2, b1.trans b2.symm⟩

/-- The hypotheses of `only_four_idempotents` can be met, also by a ring that is not commutative: the
pairs of real quaternions, with `e = (1, 0)`. -/
theorem only_four_idempotents_occurs :
    {x : Quaternion ℝ × Quaternion ℝ | x ^ 2 = x} = {0, 1, (1, 0), 1 - (1, 0)} ∧
    {x : Quaternion ℝ × Quaternion ℝ | x ^ 2 = x}.ncard = 4 ∧
    ∃ x y : Quaternion ℝ × Quaternion ℝ, x * y ≠ y * x := by
  have h : {x : Quaternion ℝ × Quaternion ℝ | x ^ 2 = x} = {0, 1, (1, 0), 1 - (1, 0)} := by
    ext ⟨a, b⟩
    have sq : ∀ q : Quaternion ℝ, q ^ 2 = q ↔ q = 0 ∨ q = 1 := fun q => by
      rw [pow_two]; exact IsIdempotentElem.iff_eq_zero_or_one
    simp only [Set.mem_ofPred_eq, Prod.pow_mk, sq, Set.mem_insert_iff,
      Set.mem_singleton_iff, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one,
      Prod.fst_sub, Prod.snd_sub, sub_self, sub_zero]
    tauto
  refine ⟨h, ?_, (⟨0, 1, 0, 0⟩, 0), (⟨0, 0, 1, 0⟩, 0), ?_⟩
  · rw [h, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_pair] <;>
      simp [Prod.ext_iff]
  · intro hxy
    have := congrArg (fun p : Quaternion ℝ × Quaternion ℝ => p.1.imK) hxy
    norm_num at this

end Arche.Drills.Items.OneElement
