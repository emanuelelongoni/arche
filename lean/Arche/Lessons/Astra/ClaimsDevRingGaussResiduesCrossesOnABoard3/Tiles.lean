import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevRingGaussResiduesCrossesOnABoard3.Tiles

/-- Representatives are specified by divisibility of the difference.
Uniqueness concerns the whole ordered pair of quotient and representative. -/
theorem certificate (z : GaussianInt) (hz : z ≠ 0) (T : Set GaussianInt)
    (rep : ∀ w : GaussianInt, ∃! s, s ∈ T ∧ z ∣ w - s) (w : GaussianInt) :
    ∃! p : GaussianInt × GaussianInt, p.2 ∈ T ∧ w = p.1 * z + p.2 := by
  obtain ⟨s,⟨hs,q,hq⟩,uniq⟩ := rep w
  have eq : w = q*z+s := sub_eq_iff_eq_add.mp (hq.trans (mul_comm _ _))
  refine ⟨(q,s),⟨hs,eq⟩,?_⟩
  rintro ⟨u,t⟩ ⟨ht,e⟩
  change w = u*z+t at e
  have ts : t = s := uniq t ⟨ht,u,by rw [e,add_sub_cancel_right,mul_comm]⟩
  subst t
  have uq := mul_right_cancel₀ hz (add_right_cancel (e.symm.trans eq))
  exact Prod.ext uq rfl
end Arche.Lessons.Astra.ClaimsDevRingGaussResiduesCrossesOnABoard3.Tiles
