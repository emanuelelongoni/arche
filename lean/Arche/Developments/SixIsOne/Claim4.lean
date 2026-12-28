import Mathlib.Data.Matrix.Mul
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.SixIsOne.Claim4

/-!
Certificate for the claim `m4` of `dev.ring.cancel.corner.six-is-one`, stated in the section
"The largest part".

Rows and columns are counted from `0`, so the first two are those with the numbers `0` and `1`.
-/

/-- The real matrix with four rows and columns that has `1, 1, 0, 0` on the diagonal and `0`
elsewhere. -/
def e₂ : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![1, 1, 0, 0]

/-- A matrix with two rows and columns, put into the corner of a matrix with four. -/
def put (m : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![m 0 0, m 0 1, 0, 0; m 1 0, m 1 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]

/-- Multiplying by `e₂` on the left keeps the first two rows and makes the others zero. -/
theorem left_apply (r : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4) :
    (e₂ * r) i j = if i < 2 then r i j else 0 := by
  rw [e₂, Matrix.diagonal_mul]
  fin_cases i <;> simp

/-- Multiplying by `e₂` on the right keeps the first two columns and makes the others zero. -/
theorem right_apply (r : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4) :
    (r * e₂) i j = if j < 2 then r i j else 0 := by
  rw [e₂, Matrix.mul_diagonal]
  fin_cases j <;> simp

/-- The product `e₂ r e₂` is the corner of `r`. -/
theorem both (r : Matrix (Fin 4) (Fin 4) ℝ) :
    e₂ * r * e₂ = put !![r 0 0, r 0 1; r 1 0, r 1 1] := by
  ext i j
  rw [right_apply, left_apply]
  fin_cases i <;> fin_cases j <;> simp [put]

/-- The claim `m4`. -/
theorem certificate :
    -- the matrix `e₂`: what the products `er` and `re` are, and which matrices are of the form `ere`
    (e₂ ^ 2 = e₂ ∧
      (∀ (r : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4), (e₂ * r) i j = if i < 2 then r i j else 0) ∧
      (∀ (r : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4), (r * e₂) i j = if j < 2 then r i j else 0) ∧
      {s | ∃ r, s = e₂ * r * e₂} = {s | ∀ i j, 2 ≤ i ∨ 2 ≤ j → s i j = 0}) ∧
    -- these matrices are a copy of the ring of matrices with two rows and columns
    (Function.Injective put ∧ Set.range put = {s | ∃ r, s = e₂ * r * e₂} ∧
      (∀ m n, put (m + n) = put m + put n) ∧ (∀ m n, put (m * n) = put m * put n) ∧
      put 1 = e₂) ∧
    -- the functions from a set to the real numbers
    (∀ (X : Type*) (e : X → ℝ), (e ^ 2 = e ↔ ∀ x, e x = 0 ∨ e x = 1) ∧
      (e ^ 2 = e → {s | ∃ r, s = e * r * e} = {s | ∀ x, e x = 0 → s x = 0})) ∧
    -- an inverse on one side, in any ring; `e` is zero only if `ba = 1`
    (∀ (R : Type*) [Ring R] (a b : R), a * b = 1 →
      (1 - b * a) ^ 2 = 1 - b * a ∧ (1 - b * a = 0 ↔ b * a = 1) ∧
      ∀ s, (∃ r, s = (1 - b * a) * r * (1 - b * a)) → a * s = 0 ∧ s * b = 0) := by
  have hr : Set.range put = {s | ∃ r, s = e₂ * r * e₂} := by
    ext s
    constructor
    · rintro ⟨m, rfl⟩
      refine ⟨put m, ?_⟩
      rw [both]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [put]
    · rintro ⟨r, rfl⟩
      exact ⟨_, (both r).symm⟩
  refine ⟨⟨?_, left_apply, right_apply, ?_⟩, ⟨?_, hr, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [pow_two, e₂, Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    fin_cases i <;> simp
  · ext s
    constructor
    · rintro ⟨r, rfl⟩ i j h
      rw [right_apply, left_apply]
      rcases h with h | h
      · rw [ite_eq_right (not_lt.2 h), ite_self]
      · rw [ite_eq_right (not_lt.2 h)]
    · intro h
      refine ⟨s, ?_⟩
      ext i j
      rw [right_apply, left_apply]
      by_cases hj : j < 2
      · by_cases hi : i < 2
        · rw [ite_eq_left hj, ite_eq_left hi]
        · rw [ite_eq_left hj, ite_eq_right hi, h i j (Or.inl (not_lt.1 hi))]
      · rw [ite_eq_right hj, h i j (Or.inr (not_lt.1 hj))]
  · intro m n h
    ext i j
    have h1 := congrFun (congrFun h (Fin.castLE (by decide) i)) (Fin.castLE (by decide) j)
    fin_cases i <;> fin_cases j <;> simpa [put] using h1
  · intro m n
    ext i j
    fin_cases i <;> fin_cases j <;> simp [put]
  · intro m n
    ext i j
    fin_cases i <;> fin_cases j <;> simp [put, Matrix.mul_apply, Fin.sum_univ_succ]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [put, e₂]
  · intro X e
    have key : e ^ 2 = e ↔ ∀ x, e x = 0 ∨ e x = 1 := by
      rw [funext_iff]
      refine forall_congr' fun x => ?_
      rw [Pi.pow_apply]
      constructor
      · intro h
        have h1 : e x * (e x - 1) = 0 := by linear_combination h
        exact (mul_eq_zero.1 h1).imp id sub_eq_zero.1
      · rintro (h | h) <;> rw [h] <;> norm_num
    refine ⟨key, fun he => ?_⟩
    ext s
    constructor
    · rintro ⟨r, rfl⟩ x hx
      simp [hx]
    · intro h
      refine ⟨s, funext fun x => ?_⟩
      rcases key.1 he x with hx | hx
      · simp [hx, h x hx]
      · simp [hx]
  · intro R _ a b hab
    have h1 : a * (1 - b * a) = 0 := by rw [mul_sub, mul_one, ← mul_assoc, hab, one_mul, sub_self]
    have h2 : (1 - b * a) * b = 0 := by rw [sub_mul, one_mul, mul_assoc, hab, mul_one, sub_self]
    refine ⟨?_, by rw [sub_eq_zero, eq_comm], ?_⟩
    · rw [pow_two]
      nth_rewrite 1 [sub_mul]
      rw [one_mul, mul_assoc, h1, mul_zero, sub_zero]
    · rintro s ⟨r, rfl⟩
      exact ⟨by rw [← mul_assoc, ← mul_assoc, h1, zero_mul, zero_mul],
        by rw [mul_assoc, h2, mul_zero]⟩

end Arche.Developments.SixIsOne.Claim4
