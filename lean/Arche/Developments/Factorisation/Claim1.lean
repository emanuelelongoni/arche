import Arche.Lessons.Linear.LUMinors
import Mathlib.LinearAlgebra.Matrix.Transvection

set_option autoImplicit false

namespace Arche.Developments.Factorisation.Claim1

/-!
Certificate for the claim `m1` of `dev.lin.pivot.lu.factorisation`, stated at the end of the section
"Three factors".

`Arche.Pivots.LU A L U` says that `L` is lower triangular with ones on the diagonal, that `U` is upper
triangular, and that `L * U = A`. Lean counts rows from `0`, so the first `n - 1` diagonal entries of
`U` are the `U k k` with `k + 1 < n`.
-/

open Matrix Arche.Pivots Arche.Lessons.Linear.LDU Arche.Lessons.Linear.LUMinors

variable {K : Type*} [Field K] {n : ℕ}

/-- If `U k k = 0` and there is a row `r = k + 1` below, then row `k` of `U` can be added to row `r`.
This gives a second factorisation, with another `L`. -/
theorem second_way {A L U : Matrix (Fin n) (Fin n) K} (h : LU A L U) {k r : Fin n}
    (hr : r.val = k.val + 1) (z : U k k = 0) :
    LU A (L * transvection r k (-1)) (transvection r k 1 * U) ∧
      L * transvection r k (-1) ≠ L := by
  have kr : k < r := by change k.val < r.val; omega
  have low : UnitLower (transvection r k (-1 : K)) := by
    refine ⟨fun i j ij => ?_, fun i => ?_⟩
    · have : ¬ (r = i ∧ k = j) := by
        rintro ⟨rfl, rfl⟩
        exact absurd ij kr.not_gt
      simp [transvection, ij.ne, this]
    · have : ¬ (r = i ∧ k = i) := by
        rintro ⟨rfl, rfl⟩
        exact lt_irrefl _ kr
      simp [transvection, this]
  have l := (unitTriangular K n).1 _ _ (unitLower h) low
  refine ⟨⟨fun i j ij => l.1 i j ij, l.2, fun i j (ij : j < i) => ?_, ?_⟩, fun e => ?_⟩
  · by_cases hi : i = r
    · subst hi
      have kj : U k j = 0 := by
        rcases lt_or_ge j k with a | a
        · exact h.2.2.1 a
        · obtain rfl : j = k := Fin.ext (by
            have : j.val < i.val := ij
            have : k.val ≤ j.val := a
            omega)
          exact z
      rw [transvection_mul_apply_same, h.2.2.1 ij, kj, mul_zero, add_zero]
    · rw [transvection_mul_apply_of_ne _ _ _ _ hi]
      exact h.2.2.1 ij
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (transvection r k (-1)),
      transvection_mul_transvection_same _ _ kr.ne', neg_add_cancel, transvection_zero,
      Matrix.one_mul, h.2.2.2]
  · have g := congrFun (congrFun e r) k
    rw [mul_transvection_apply_same, h.2.1 r] at g
    simp at g

/-- If `M` is lower triangular with ones on the diagonal, `U` and `M * U` are upper triangular, and no
diagonal entry of `U` except perhaps the last is `0`, then `M` is the identity matrix. The columns are
treated from left to right. -/
theorem eq_one {M U : Matrix (Fin n) (Fin n) K} (m : UnitLower M) (u : U.IsUpperTriangular)
    (mu : (M * U).IsUpperTriangular) (nz : ∀ k : Fin n, k.val + 1 < n → U k k ≠ 0) : M = 1 := by
  have below : ∀ (c : ℕ) (i j : Fin n), j.val = c → j < i → M i j = 0 := by
    intro c
    induction c using Nat.strong_induction_on with
    | _ c ih =>
      intro i j hj ji
      have e : (M * U) i j = 0 := mu ji
      rw [Matrix.mul_apply, Finset.sum_eq_single j] at e
      · refine (mul_eq_zero.mp e).resolve_right (nz j ?_)
        have : j.val < i.val := ji
        omega
      · intro l _ hl
        rcases lt_or_gt_of_ne hl with a | a
        · rw [ih l.val (hj ▸ a) i l rfl (a.trans ji), zero_mul]
        · rw [u a, mul_zero]
      · simp
  ext i j
  rcases lt_trichotomy i j with a | rfl | a
  · rw [m.1 i j a, one_apply_ne a.ne]
  · rw [m.2, one_apply_eq]
  · rw [below j.val i j rfl a, one_apply_ne a.ne']

/-- The claim `m1`: a factorisation `A = LU` over a field is the only one of `A` exactly when the
first `n - 1` diagonal entries of `U` are all different from `0`. The matrix `A` need not be
invertible. -/
theorem certificate (K : Type*) [Field K] (n : ℕ) (A L U : Matrix (Fin n) (Fin n) K)
    (h : LU A L U) :
    (∀ L' U', LU A L' U' → L' = L ∧ U' = U) ↔ ∀ k : Fin n, k.val + 1 < n → U k k ≠ 0 := by
  constructor
  · intro only k hk z
    obtain ⟨g, ne⟩ := second_way h (r := ⟨k.val + 1, hk⟩) rfl z
    exact ne (only _ _ g).1
  · intro nz L' U' g
    obtain ⟨S, s, ls, sl⟩ := (unitTriangular K n).2.1 L' (unitLower g)
    have e : S * L * U = U' := by
      rw [Matrix.mul_assoc, h.2.2.2, ← g.2.2.2, ← Matrix.mul_assoc, sl, Matrix.one_mul]
    have one : S * L = 1 := eq_one ((unitTriangular K n).1 _ _ s (unitLower h)) h.2.2.1
      (by rw [e]; exact g.2.2.1) nz
    refine ⟨?_, by rw [← e, one, Matrix.one_mul]⟩
    rw [← Matrix.mul_one L', ← one, ← Matrix.mul_assoc, ls, Matrix.one_mul]

end Arche.Developments.Factorisation.Claim1
