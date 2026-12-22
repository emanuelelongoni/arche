import Mathlib.RingTheory.Ideal.Span
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing

namespace Arche.Developments.RingCrtPairWhichRemaindersOccur.Check05

universe u

abbrev M := Matrix (Fin 2) (Fin 2) ℤ

/-- Matrices whose first column is zero: a left ideal. -/
def firstColumnZero : Ideal M where
  carrier := {A | A 0 0 = 0 ∧ A 1 0 = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro A B ⟨h1, h2⟩ ⟨k1, k2⟩
    simp [h1, h2, k1, k2]
  smul_mem' := by
    rintro c A ⟨h1, h2⟩
    constructor <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h1, h2]

/-- Matrices whose second column is zero: a left ideal. -/
def secondColumnZero : Ideal M where
  carrier := {A | A 0 1 = 0 ∧ A 1 1 = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro A B ⟨h1, h2⟩ ⟨k1, k2⟩
    simp [h1, h2, k1, k2]
  smul_mem' := by
    rintro c A ⟨h1, h2⟩
    constructor <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h1, h2]

def a : M := !![0, 0; 0, 1]
def b : M := !![1, 0; 0, 0]
def N : M := !![0, 0; 1, 0]

theorem a_mem : a ∈ firstColumnZero := show a 0 0 = 0 ∧ a 1 0 = 0 by simp [a]
theorem b_mem : b ∈ secondColumnZero := show b 0 1 = 0 ∧ b 1 1 = 0 by simp [b]
theorem a_add_b : a + b = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [a, b]
theorem N_not_mem : N ∉ firstColumnZero := by
  intro h
  have : N 1 0 = 0 := h.2
  simp [N] at this
theorem a_mul_N : a * N = N := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [a, N, Matrix.mul_apply, Fin.sum_univ_two]
theorem b_mul_zero : b * (0 : M) = 0 := mul_zero _

/-- Statements 1 and 3 hold for all left ideals of all rings with `1 = a + b`; statements 2
and 4 each fail for some such data. -/
theorem certificate :
    -- statement 1
    (∀ (R : Type u) [Ring R] (I J : Ideal R) (a b : R), a ∈ I → b ∈ J → 1 = a + b →
      ∀ r s : R, (r * b + s * a) - r ∈ I ∧ (r * b + s * a) - s ∈ J) ∧
    -- statement 2 fails
    (∃ (R : Type) (_ : Ring R) (I J : Ideal R) (a b : R), a ∈ I ∧ b ∈ J ∧ 1 = a + b ∧
      ¬ ∀ r s : R, (b * r + a * s) - r ∈ I ∧ (b * r + a * s) - s ∈ J) ∧
    -- statement 3
    (∀ (R : Type u) [Ring R] (I J : Ideal R) (a b : R), a ∈ I → b ∈ J → 1 = a + b →
      ∀ r s x y : R, x - r ∈ I → x - s ∈ J → y - r ∈ I → y - s ∈ J → x - y ∈ I ⊓ J) ∧
    -- statement 4 fails
    (∃ (R : Type) (_ : Ring R) (I J : Ideal R) (a b : R), a ∈ I ∧ b ∈ J ∧ 1 = a + b ∧
      ¬ ∀ r r' t t' : R, r - r' ∈ I → t - t' ∈ I → r * t - r' * t' ∈ I) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ I J a b ha hb h r s
    have hb' : b = 1 - a := by rw [h]; abel
    have ha' : a = 1 - b := by rw [h]; abel
    constructor
    · have : (r * b + s * a) - r = (s - r) * a := by
        rw [hb']; noncomm_ring
      rw [this]; exact I.mul_mem_left _ ha
    · have : (r * b + s * a) - s = (r - s) * b := by
        rw [ha']; noncomm_ring
      rw [this]; exact J.mul_mem_left _ hb
  · refine ⟨M, inferInstance, firstColumnZero, secondColumnZero, a, b, a_mem, b_mem,
      a_add_b.symm, fun h => ?_⟩
    have h1 := (h 0 N).1
    rw [mul_zero, zero_add, sub_zero, a_mul_N] at h1
    exact N_not_mem h1
  · intro R _ I J _ _ _ _ _ r s x y h1 h2 h3 h4
    rw [Submodule.mem_inf]
    constructor
    · have : x - y = (x - r) - (y - r) := by abel
      rw [this]; exact sub_mem h1 h3
    · have : x - y = (x - s) - (y - s) := by abel
      rw [this]; exact sub_mem h2 h4
  · refine ⟨M, inferInstance, firstColumnZero, secondColumnZero, a, b, a_mem, b_mem,
      a_add_b.symm, fun h => ?_⟩
    have h1 := h a 0 N N (by rw [sub_zero]; exact a_mem) (by rw [sub_self]; exact zero_mem _)
    rw [zero_mul, sub_zero, a_mul_N] at h1
    exact N_not_mem h1

#print axioms certificate
end Arche.Developments.RingCrtPairWhichRemaindersOccur.Check05
