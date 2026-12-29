import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaPiecesQuestionTooStiff1.Fingers
open MeasureTheory Set Real
noncomputable section

theorem certificate {X : Type*} {R : Type*} [CommSemiring R]
    (V : Submodule R (X → R)) (a : V →ₗ[R] V →ₗ[R] R)
    (symm : ∀ u v, a u v = a v u) (x y : X) (Zx Zy : V)
    (hx : ∀ v : V, a v Zx = v.val x) (hy : ∀ v : V, a v Zy = v.val y) :
    Zx.val y = Zy.val x := by
  rw [← hy, symm, hx]

end
end Arche.Lessons.Astra.ClaimsDevAnaPiecesQuestionTooStiff1.Fingers
