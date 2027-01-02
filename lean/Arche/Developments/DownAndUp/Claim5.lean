import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace Arche.Developments.DownAndUp.Claim5

/-!
Certificate for the claim `m5` of `dev.nt.quadratic.ternary.down-and-up`, stated in the sections
"Down to the ground" and "Up again".
-/

/-- The formula that leads from a solution for `b'` to one for `b`, in every commutative ring. -/
theorem up {R : Type*} [CommRing R] {a b b' t X Y Z : R} (e : t ^ 2 - a = b * b')
    (h : Z ^ 2 = a * X ^ 2 + b' * Y ^ 2) :
    (t * Z + a * X) ^ 2 = a * (Z + t * X) ^ 2 + b * (b' * Y) ^ 2 := by
  linear_combination (t ^ 2 - a) * h + b' * Y ^ 2 * e

/-- The claim `m5`. -/
theorem certificate :
    -- the three steps of the stairs
    ((20 : ℤ) ^ 2 - 46 = 59 * 6 ∧ (12 : ℤ) ^ 2 - 6 = 46 * 3 ∧ (3 : ℤ) ^ 2 - 6 = 3 * 1) ∧
    -- the formula for the way up
    (∀ (R : Type*) [CommRing R] (a b b' t X Y Z : R), t ^ 2 - a = b * b' →
      Z ^ 2 = a * X ^ 2 + b' * Y ^ 2 →
      ∀ x y z : R, z = t * Z + a * X → x = Z + t * X → y = b' * Y →
        z ^ 2 = a * x ^ 2 + b * y ^ 2) ∧
    -- its first use: from (0, 1, 1) for the numbers 6 and 1 to (1, 1, 3) for 6 and 3, with t = 3
    ((1 : ℤ) ^ 2 = 6 * 0 ^ 2 + 1 * 1 ^ 2 ∧
      (3 : ℤ) * 1 + 6 * 0 = 3 ∧ (1 : ℤ) + 3 * 0 = 1 ∧ (1 : ℤ) * 1 = 1 ∧
      (3 : ℤ) ^ 2 = 6 * 1 ^ 2 + 3 * 1 ^ 2) := by
  refine ⟨by norm_num, ?_, by norm_num⟩
  rintro R _ a b b' t X Y Z e h x y z rfl rfl rfl
  exact up e h

end Arche.Developments.DownAndUp.Claim5
