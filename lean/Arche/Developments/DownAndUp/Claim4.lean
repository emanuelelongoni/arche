import Arche.Lessons.QuadraticForms.Ternary

set_option autoImplicit false

namespace Arche.Developments.DownAndUp.Claim4

open Arche.Lessons.QuadraticForms Shared

/-!
Certificate for the claim `m4` of `dev.nt.quadratic.ternary.down-and-up`, stated in the sections
"One step down" and "One step": the number `b` may be replaced by `b'`.

The claim asks for characteristic other than 2 and for `a` other than 0. The proof needs neither, so
the theorem holds for every field and every `a`.
-/

/-- The claim `m4`. -/
theorem certificate {K : Type*} [Field K] (a b b' t : K) (hb : b ≠ 0) (hb' : b' ≠ 0)
    (e : t ^ 2 - a = b * b') :
    (∃ x y z : K, (x, y, z) ≠ (0, 0, 0) ∧ z ^ 2 = a * x ^ 2 + b * y ^ 2) ↔
      ∃ x y z : K, (x, y, z) ≠ (0, 0, 0) ∧ z ^ 2 = a * x ^ 2 + b' * y ^ 2 := by
  have h : hilb a b = hilb a b' := Ternary.replace (t := t) hb hb' (by linear_combination e)
  change Solvable a b ↔ Solvable a b'
  rw [← hilb_one, ← hilb_one, h]

end Arche.Developments.DownAndUp.Claim4
