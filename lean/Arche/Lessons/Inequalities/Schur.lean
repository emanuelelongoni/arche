import Mathlib

namespace Arche.Lessons.Inequalities.Schur

/-- ana.ineq.schur.proof. Positive integers are indexed by natural numbers ≥ 1. -/
theorem schur (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (t : ℕ) (_ht : 1 ≤ t) :
    0 ≤ x^t*(x-y)*(x-z)+y^t*(y-z)*(y-x)+z^t*(z-x)*(z-y) := by
  let S := fun a b c : ℝ => a^t*(a-b)*(a-c)+b^t*(b-c)*(b-a)+c^t*(c-a)*(c-b)
  have sort : ∃ a b c, 0 ≤ c ∧ c ≤ b ∧ b ≤ a ∧ S x y z = S a b c := by
    rcases le_total x y with h|h
    · rcases le_total y z with k|k
      · exact ⟨z,y,x,hx,h,k,by unfold S; ring⟩
      rcases le_total x z with l|l
      · exact ⟨y,z,x,hx,l,k,by unfold S; ring⟩
      exact ⟨y,x,z,hz,l,h,by unfold S; ring⟩
    rcases le_total x z with k|k
    · exact ⟨z,x,y,hy,h,k,by unfold S; ring⟩
    rcases le_total y z with l|l
    · exact ⟨x,z,y,hy,l,k,by unfold S; ring⟩
    exact ⟨x,y,z,hz,l,h,rfl⟩
  obtain ⟨a,b,c,hc,hcb,hba,e⟩ := sort
  change 0 ≤ S x y z
  rw [e]
  have factor : S a b c =
      (a-b)*(a^t*(a-c)-b^t*(b-c))+c^t*(a-c)*(b-c) := by unfold S; ring
  have hb := hc.trans hcb
  have diff := sub_nonneg.mpr hcb
  have larger := mul_le_mul (pow_le_pow_left₀ hb hba t)
    (show b-c ≤ a-c by linarith) diff (pow_nonneg (hb.trans hba) t)
  rw [factor]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hba) (sub_nonneg.mpr larger))
    (mul_nonneg (mul_nonneg (pow_nonneg hc t) (sub_nonneg.mpr (hcb.trans hba))) diff)

end Arche.Lessons.Inequalities.Schur
