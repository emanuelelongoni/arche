import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevRingGaussPowerMirrorBySeven3.Square

theorem certificate (x y : ℤ) :
    (2 : GaussianInt) ∣ (⟨x,y⟩ : GaussianInt)^2 - ⟨x+y,0⟩ := by
  obtain ⟨u,hu⟩ := Int.even_mul_pred_self x
  obtain ⟨v,hv⟩ := Int.even_mul_succ_self y
  refine ⟨⟨u-v,x*y⟩, ?_⟩
  rw [sq, show (2 : GaussianInt) = ⟨2,0⟩ by rfl]
  ext
  · change x*x + (-1)*y*y - (x+y) = 2*(u-v) + (-1)*0*(x*y)
    linear_combination hu - hv
  · change x*y + y*x - 0 = 2*(x*y) + 0*(u-v)
    ring

end Arche.Lessons.Astra.ClaimsDevRingGaussPowerMirrorBySeven3.Square
