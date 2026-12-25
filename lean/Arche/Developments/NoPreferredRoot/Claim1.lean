import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.NoPreferredRoot.Claim1

/-!
Certificate for the claim `m1` of `dev.fld.embeddings.splitting-unique.no-preferred-root`, stated
in the opening. The real number `r`, seen as an element of the field `B`, is `algebraMap ℝ B r`.
-/

/-- The claim `m1`, for every field `B` that contains the real numbers and a root `y` of
`Y² + Y + 1`. -/
theorem certificate (B : Type*) [Field B] [Algebra ℝ B] (y : B) (hy : y ^ 2 + y + 1 = 0) :
    -- the calculation of the friend
    (2 * y + 1) ^ 2 = -3 ∧
    -- the elements with the square -1 are exactly these two
    (∀ z : B, z ^ 2 = -1 ↔
      z = (2 * y + 1) / algebraMap ℝ B √3 ∨ z = -((2 * y + 1) / algebraMap ℝ B √3)) ∧
    -- and they are different
    (2 * y + 1) / algebraMap ℝ B √3 ≠ -((2 * y + 1) / algebraMap ℝ B √3) ∧
    -- the friend's equation has the solutions `y` and `-1 - y`
    (∀ z : B, z ^ 2 + z + 1 = 0 ↔ z = y ∨ z = -1 - y) ∧
    -- and the other solution exchanges the two signs
    2 * (-1 - y) + 1 = -(2 * y + 1) := by
  have number (n : ℕ) [n.AtLeastTwo] : (ofNat(n) : B) ≠ 0 := by
    have := (algebraMap ℝ B).injective.ne (OfNat.ofNat_ne_zero (R := ℝ) n)
    rwa [map_ofNat, map_zero] at this
  have square : (2 * y + 1) ^ 2 = -3 := by linear_combination 4 * hy
  have root3 : (algebraMap ℝ B √3) ^ 2 = 3 := by
    rw [← map_pow, Real.sq_sqrt (by norm_num), map_ofNat]
  have root : ((2 * y + 1) / algebraMap ℝ B √3) ^ 2 = -1 := by
    rw [div_pow, square, root3, neg_div, div_self (number 3)]
  refine ⟨square, fun z => ?_, fun h => ?_, fun z => ?_, by ring⟩
  · rw [← root, sq_eq_sq_iff_eq_or_eq_neg]
  · -- otherwise twice the number is 0, and so its square is not -1
    have zero : (2 * y + 1) / algebraMap ℝ B √3 = 0 :=
      (mul_eq_zero.mp (by linear_combination h :
        (2 : B) * ((2 * y + 1) / algebraMap ℝ B √3) = 0)).resolve_left (number 2)
    rw [zero] at root
    simp at root
  · have factor : z ^ 2 + z + 1 = (z - y) * (z - (-1 - y)) := by linear_combination hy
    rw [factor, mul_eq_zero, sub_eq_zero, sub_eq_zero]

end Arche.Developments.NoPreferredRoot.Claim1
