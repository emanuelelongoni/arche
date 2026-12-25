import Mathlib.Basic.Complex.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct

set_option autoImplicit false

namespace Arche.Developments.PerpToItself.Claim5

/-!
Certificate for the claim `m5` of `dev.lin.nearest.form.perpendicular-to-itself`, stated in the
problem "Where is a vector perpendicular to itself?". The remainders modulo `p` are `ZMod p`.
-/

/-- Over any field a vector `(x, y)` other than 0 with `x² + y² = 0` exists exactly if `-1` is a
square. -/
theorem exists_iff {K : Type*} [Field K] :
    (∃ x y : K, (x, y) ≠ (0, 0) ∧ x ^ 2 + y ^ 2 = 0) ↔ ∃ c : K, c ^ 2 = -1 := by
  constructor
  · rintro ⟨x, y, hne, h⟩
    have hy : y ≠ 0 := by
      rintro rfl
      have hx : x = 0 := by simpa using h
      exact hne (by rw [hx])
    refine ⟨x / y, ?_⟩
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hy)]
    linear_combination h
  · rintro ⟨c, hc⟩
    exact ⟨c, 1, by simp, by rw [hc]; ring⟩

/-- The claim `m5`. -/
theorem certificate :
    -- modulo an odd prime `p`
    (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
      -- length two: exactly if `-1` is a square
      ((∃ x y : ZMod p, (x, y) ≠ (0, 0) ∧ x ^ 2 + y ^ 2 = 0) ↔ ∃ c : ZMod p, c ^ 2 = -1) ∧
      -- length three: always, with a vector `(x, y, 1)`
      (∃ x y : ZMod p, x ^ 2 + y ^ 2 + 1 = 0)) ∧
    -- `-1` is a square modulo 5 and 13, but not modulo 3 and 7
    ((∃ c : ZMod 5, c ^ 2 = -1) ∧ (∃ c : ZMod 13, c ^ 2 = -1) ∧
      (¬ ∃ c : ZMod 3, c ^ 2 = -1) ∧ (¬ ∃ c : ZMod 7, c ^ 2 = -1)) ∧
    -- and so for the vectors of length two
    ((∃ x y : ZMod 5, (x, y) ≠ (0, 0) ∧ x ^ 2 + y ^ 2 = 0) ∧
      (∃ x y : ZMod 13, (x, y) ≠ (0, 0) ∧ x ^ 2 + y ^ 2 = 0) ∧
      (¬ ∃ x y : ZMod 3, (x, y) ≠ (0, 0) ∧ x ^ 2 + y ^ 2 = 0) ∧
      (¬ ∃ x y : ZMod 7, (x, y) ≠ (0, 0) ∧ x ^ 2 + y ^ 2 = 0)) ∧
    -- real numbers: only the zero vector, for three numbers and in any length
    (∀ x y z : ℝ, x ^ 2 + y ^ 2 + z ^ 2 = 0 → x = 0 ∧ y = 0 ∧ z = 0) ∧
    (∀ (n : ℕ) (v : Fin n → ℝ), v ⬝ᵥ v = 0 → v = 0) ∧
    -- complex numbers: `(1, i)`
    (1 : ℂ) ^ 2 + Complex.I ^ 2 = 0 := by
  refine ⟨fun p _ _ => ⟨exists_iff, ?_⟩, by decide, by decide, fun x y z h => ?_,
    fun n v => dotProduct_self_eq_zero.1, by simp⟩
  · obtain ⟨x, y, h⟩ := ZMod.sq_add_sq p (-1)
    exact ⟨x, y, by rw [h]; ring⟩
  · refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]

end Arche.Developments.PerpToItself.Claim5
