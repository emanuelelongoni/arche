import Arche.Developments.RingSplittingIdempotentOneElement.Shared

set_option autoImplicit false

namespace Arche.Developments.RingSplittingIdempotentOneElement.Claim5
open Arche.RingSplitting Shared
open Arche.ZeroDivisors (Mat P N)

/-!
Certificate for the claim `m5` of `dev.ring.splitting.idempotent.one-element`, stated in the section
"An idempotent that does not commute".

`Mat` is the ring of the `2 × 2` matrices with integer entries, `P` has the rows `(1, 0)`, `(0, 0)`,
and `N` has the rows `(0, 0)`, `(1, 0)`. As in the text, the equation `XP = PX` gives `b = c = 0` for
the matrix `X` with the rows `(a, b)`, `(c, d)`, and then `XN = NX` gives `a = d`.
-/

universe v w

/-- `XP = PX` says that the two entries off the diagonal are `0`. -/
theorem commutes_P (X : Mat) (h : X * P = P * X) : X 0 1 = 0 ∧ X 1 0 = 0 := by
  constructor
  · have := congrFun (congrFun h 0) 1
    simpa [P, Matrix.mul_apply, Fin.sum_univ_two, eq_comm] using this
  · have := congrFun (congrFun h 1) 0
    simpa [P, Matrix.mul_apply, Fin.sum_univ_two] using this

/-- `XN = NX` makes the two entries on the diagonal equal. -/
theorem commutes_N (X : Mat) (h : X * N = N * X) : X 0 0 = X 1 1 := by
  have := congrFun (congrFun h 1) 0
  simpa [N, Matrix.mul_apply, Fin.sum_univ_two, eq_comm] using this

theorem scalar (X : Mat) (hP : X * P = P * X) (hN : X * N = N * X) : X = X 0 0 • (1 : Mat) := by
  obtain ⟨hb, hc⟩ := commutes_P X hP
  have hd := commutes_N X hN
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hb, hc, ← hd]

/-- `(a · 1)² = a · 1` says that `a² = a`. -/
theorem square (a : ℤ) (h : (a • (1 : Mat)) * (a • (1 : Mat)) = a • (1 : Mat)) : a * a = a := by
  rw [smul_mul_assoc, one_mul, smul_smul] at h
  have := congrFun (congrFun h 0) 0
  simpa using this

theorem zero_or_one (a : ℤ) (h : a * a = a) : a = 0 ∨ a = 1 := by
  have : a * (a - 1) = 0 := by rw [mul_sub, mul_one, h, sub_self]
  exact (mul_eq_zero.mp this).imp_right sub_eq_zero.mp

theorem central_idempotents (X : Mat) (hX : X * X = X) (hc : Central X) : X = 0 ∨ X = 1 := by
  have hs := scalar X (hc P) (hc N)
  rcases zero_or_one _ (square _ (hs ▸ hX)) with h | h
  · exact Or.inl (by rw [hs, h, zero_smul])
  · exact Or.inr (by rw [hs, h, one_smul])

/-- The claim `m5`. -/
theorem certificate :
    (P = !![1, 0; 0, 0] ∧ N = !![0, 0; 1, 0]) ∧
    -- a matrix that commutes with `P` and with `N` is `a · 1`, and if it is idempotent, `a² = a`
    (∀ X : Mat, X * P = P * X → X * N = N * X →
      ∃ a : ℤ, X = a • (1 : Mat) ∧ (X * X = X → a ^ 2 = a)) ∧
    -- the central idempotents
    (∀ X : Mat, (X * X = X ∧ ∀ Y, X * Y = Y * X) ↔ X = 0 ∨ X = 1) ∧
    -- no product of two nonzero rings
    (∀ (A : Type v) (B : Type w) [Ring A] [Ring B] [Nontrivial A] [Nontrivial B],
      IsEmpty (Mat ≃+* A × B)) ∧
    -- an idempotent for every integer `c`
    (∀ c : ℤ, (!![1, 0; c, 0] : Mat) * !![1, 0; c, 0] = !![1, 0; c, 0]) ∧
    P * N = 0 ∧ N * P = N := by
  refine ⟨⟨rfl, rfl⟩, fun X hP hN => ⟨X 0 0, scalar X hP hN, fun h => ?_⟩, fun X => ⟨?_, ?_⟩,
    no_product central_idempotents, fun c => ?_, products.1, products.2.1⟩
  · rw [pow_two]
    exact square _ (scalar X hP hN ▸ h)
  · exact fun h => central_idempotents X h.1 h.2
  · rintro (rfl | rfl)
    · exact ⟨mul_zero 0, fun Y => (zero_mul Y).trans (mul_zero Y).symm⟩
    · exact ⟨mul_one 1, fun Y => (one_mul Y).trans (mul_one Y).symm⟩
  · rw [Matrix.mul_fin_two]
    simp

end Arche.Developments.RingSplittingIdempotentOneElement.Claim5
