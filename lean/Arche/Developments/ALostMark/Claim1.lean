import Arche.Lessons.Next.N1Cancel.WrongFormula

set_option autoImplicit false

namespace Arche.Developments.ALostMark.Claim1

/-!
Certificate for the claim `m1` of `dev.ring.cancel.power-additive.a-lost-mark`, stated in the opening and
under "Law or accident".
-/

open Polynomial Arche.Lessons.Next.N1Cancel.WrongFormula

/-- The claim `m1`. The clock with `m` hours is `ZMod m`, and `(ZMod m)[X]` are the polynomials with
coefficients from it. -/
theorem certificate :
    ((∀ a : ZMod 3, a ^ 3 = a) ∧ ∀ a b : ZMod 3, (a + b) ^ 3 = a ^ 3 + b ^ 3) ∧
    ((∀ a : ZMod 6, a ^ 3 = a) ∧ ∀ a b : ZMod 6, (a + b) ^ 3 = a ^ 3 + b ^ 3) ∧
    (1 + 1 : ZMod 4) ^ 4 ≠ 1 ^ 4 + 1 ^ 4 ∧
    (X + 1 : (ZMod 6)[X]) ^ 3 ≠ X ^ 3 + 1 ∧
    (X + 1 : (ZMod 3)[X]) ^ 3 = X ^ 3 + 1 := by
  refine ⟨by decide, by decide, by decide, fun h => ?_, ?_⟩
  · exact absurd (compare 6 3 h 1 (by norm_num) (by norm_num)) (by decide)
  · have := step1 3 1 Nat.prime_three (ZMod 3)[X] X 1
    simpa using this

end Arche.Developments.ALostMark.Claim1
