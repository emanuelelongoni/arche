import Arche.Lessons.Reciprocity.Spheres
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-! `x.nt.mutual.four-coordinates.solution`: the points of `x² + y² + z² + w² = 1` modulo `p`. -/

namespace Arche.Lessons.Next.N5Mutual.FourCoordinates

open Finset Reciprocity.Spheres

/-- The solutions `((x, y), (z, w))`. -/
abbrev solutions (p : ℕ) [NeZero p] : Finset ((ZMod p × ZMod p) × (ZMod p × ZMod p)) :=
  {v | v.1.1 ^ 2 + v.1.2 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 1}

/-- The pairs with `x² + y² = c`. -/
abbrev pairs (p : ℕ) [NeZero p] (c : ZMod p) : Finset (ZMod p × ZMod p) :=
  {v | v.1 ^ 2 + v.2 ^ 2 = c}

variable {p : ℕ} [hp : Fact p.Prime]

lemma pairs_card (c : ZMod p) : ((pairs p c).card : ℤ) = circle c := by
  unfold circle
  rw [← Fintype.sum_prod_type', card_filter]
  push_cast
  rfl

/-- Step 1: sort the solutions by the value `c` of `x² + y²`. -/
lemma sorted : (solutions p).card = ∑ c : ZMod p, (pairs p c).card * (pairs p (1 - c)).card := by
  rw [card_eq_sum_card_fiberwise (f := fun v => v.1.1 ^ 2 + v.1.2 ^ 2) (t := univ)
    (fun _ _ => mem_coe.mpr (mem_univ _))]
  refine sum_congr rfl fun c _ => ?_
  rw [← card_product]
  congr 1
  ext ⟨⟨x, y⟩, z, w⟩
  simp only [mem_filter, mem_univ, true_and, mem_product]
  constructor
  · rintro ⟨h, e⟩
    exact ⟨e, by linear_combination h - e⟩
  · rintro ⟨e, h⟩
    exact ⟨by linear_combination h + e, e⟩

/-- Step 2: the classes `0` and `1` give `N(0) N(1)` each, the others `(p - ε)²` each. -/
lemma total (h : p ≠ 2) : ∑ c : ZMod p, circle c * circle (1 - c) = (p : ℤ) ^ 3 - p := by
  set ε := legendreSym p (-1) with hε
  have unit : ε ^ 2 = 1 := legendreSym.sq_one p (by simp)
  have term (c : ZMod p) : circle c * circle (1 - c) = (p - ε) ^ 2 +
      ((if c = 0 then (p + (p - 1) * ε) * (p - ε) - (p - ε) ^ 2 else 0) +
       (if c = 1 then (p + (p - 1) * ε) * (p - ε) - (p - ε) ^ 2 else 0)) := by
    rw [circleCount h, circleCount h, ← hε]
    by_cases a : c = 0
    · simp [a]
    by_cases b : c = 1
    · simp [b]; ring
    · have : 1 - c ≠ 0 := sub_ne_zero.mpr (Ne.symm b)
      simp [a, b, this]; ring
  simp_rw [term]
  rw [sum_add_distrib, sum_add_distrib]
  simp only [sum_const, card_univ, ZMod.card, sum_ite_eq', mem_univ, ite_true, nsmul_eq_mul]
  calc _ = ((p : ℤ) - ε) * (2 * p + 2 * (p - 1) * ε + (p - 2) * (p - ε)) := by ring
    _ = (p - ε) * (p ^ 2 + p * ε) := by ring
    _ = p * (p ^ 2 - ε ^ 2) := by ring
    _ = p ^ 3 - p := by rw [unit]; ring

theorem count (h : p ≠ 2) : (solutions p).card = p ^ 3 - p := by
  have e : ((solutions p).card : ℤ) = (p : ℤ) ^ 3 - p := by
    rw [sorted, ← total h]
    push_cast
    simp_rw [pairs_card]
  have := Nat.le_self_pow (n := 3) (by norm_num) p
  zify [this]
  exact e

/-- The remark on `p = 3`: eight solutions with one entry `±1`, sixteen without a zero. -/
lemma three : (solutions 3).card = 24 ∧
    ({v ∈ solutions 3 | ([v.1.1, v.1.2, v.2.1, v.2.2].count 0) = 3} : Finset _).card = 8 ∧
    ({v ∈ solutions 3 | ([v.1.1, v.1.2, v.2.1, v.2.2].count 0) = 0} : Finset _).card = 16 ∧
    (∀ t : ZMod 3, t ≠ 0 ↔ t = 1 ∨ t = -1) ∧ (4 : ZMod 3) = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The remark on the matrices with determinant `1`; it holds for `p = 2` too. -/
lemma matrices :
    ({M : Matrix (Fin 2) (Fin 2) (ZMod p) | M.det = 1} : Finset _).card = p ^ 3 - p := by
  have s := Matrix.card_SL_mul_card_units (n := Fin 2) (R := ZMod p)
  rw [Matrix.card_GL_field, Nat.card_eq_fintype_card (α := (ZMod p)ˣ), ZMod.card_units] at s
  have c : Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) =
      ({M : Matrix (Fin 2) (Fin 2) (ZMod p) | M.det = 1} : Finset _).card := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    rfl
  rw [← c]
  have two := hp.out.two_le
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
  apply Nat.eq_of_mul_eq_mul_right (show 0 < m + 1 - 1 by omega)
  rw [s]
  simp only [Fin.prod_univ_two, ZMod.card]
  have a : (m + 1) ^ 2 - (m + 1) ^ 0 = m * (m + 2) := by
    rw [pow_zero, Nat.sub_eq_iff_eq_add (Nat.one_le_pow _ _ (by omega))]; ring
  have b : (m + 1) ^ 2 - (m + 1) ^ 1 = (m + 1) * m := by
    rw [Nat.sub_eq_iff_eq_add (Nat.pow_le_pow_right (by omega) (by omega))]; ring
  have d : (m + 1) ^ 3 - (m + 1) = (m + 1) * (m * (m + 2)) := by
    rw [Nat.sub_eq_iff_eq_add (Nat.le_self_pow (by norm_num) _)]; ring
  have a' : (m + 1) ^ 2 - (m + 1) ^ ((0 : Fin 2) : ℕ) = m * (m + 2) := a
  have b' : (m + 1) ^ 2 - (m + 1) ^ ((1 : Fin 2) : ℕ) = (m + 1) * m := b
  rw [a', b', d, Nat.add_sub_cancel]
  ring

/-- x.nt.mutual.four-coordinates.solution: `p³ - p` solutions for every odd prime `p`, with the two
steps of the count, and the remarks. -/
theorem fourCoordinates :
    (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
      (solutions p).card = ∑ c : ZMod p, (pairs p c).card * (pairs p (1 - c)).card ∧
      (solutions p).card = p ^ 3 - p ∧
      ({M : Matrix (Fin 2) (Fin 2) (ZMod p) | M.det = 1} : Finset _).card = p ^ 3 - p) ∧
    type_of% three :=
  ⟨fun _ _ h => ⟨sorted, count h, matrices⟩, three⟩

end Arche.Lessons.Next.N5Mutual.FourCoordinates
