import Arche.Lessons.QuadraticForms.Ternary

set_option autoImplicit false

namespace Arche.Developments.DownAndUp.Claim3

/-!
Certificate for the claim `m3` of `dev.nt.quadratic.ternary.down-and-up`, stated in the section
"One step down": the new number is smaller.
-/

/-- The claim `m3`. -/
theorem certificate (a b t b' : ℤ) (hab : |a| ≤ |b|) (hb : 2 ≤ |b|) (ht : 2 * |t| ≤ |b|)
    (e : t ^ 2 - a = b * b') : |b'| < |b| :=
  Arche.Lessons.QuadraticForms.Ternary.smaller hab hb ht (by rw [← e]; ring)

end Arche.Developments.DownAndUp.Claim3
