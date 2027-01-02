import Arche.Lessons.Next.N1Cancel.OneSided

set_option autoImplicit false

namespace Arche.Developments.TheLostConstant.Claim2

/-!
Certificate for the claim `m2` of `dev.ring.cancel.one-shift.the-lost-constant`, stated in
the section "What is lost".
-/

open Arche.Lessons.Next.N1Cancel.OneSided

/-- The claim `m2`, for every ring. It is not assumed that `b a ≠ 1`. The last part is the remark
that `e` is `0` exactly if `b a = 1`. -/
theorem certificate (R : Type*) [Ring R] (a b e : R) (hab : a * b = 1) (he : e = 1 - b * a) :
    b * a * (b * a) = b * a ∧ a * e = 0 ∧ e * b = 0 ∧ e ^ 2 = e ∧ (e = 0 ↔ b * a = 1) := by
  subst he
  refine ⟨?_, mul_defect hab, defect_mul hab, by rw [pow_two, defect_idem hab], ?_⟩
  · rw [mul_assoc, ← mul_assoc a, hab, one_mul]
  · rw [sub_eq_zero, eq_comm]

end Arche.Developments.TheLostConstant.Claim2
