import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaPiecesQuestionTooStiff1.Nested
open MeasureTheory Set Real
noncomputable section

theorem certificate {H : Type*} [AddCommGroup H] [Module ℝ H]
    (a : H →ₗ[ℝ] H →ₗ[ℝ] ℝ) (symm : ∀ x y, a x y = a y x)
    (pos : ∀ x, 0 ≤ a x x) (f : H →ₗ[ℝ] ℝ)
    (V W : Submodule ℝ H) (sub : V ≤ W)
    (u v w : H) (hv : v ∈ V) (hw : w ∈ W)
    (sol : ∀ x, a u x = f x)
    (sv : ∀ x ∈ V, a v x = f x) (sw : ∀ x ∈ W, a w x = f x) :
    f v ≤ f w ∧ f w ≤ f u := by
  have cmp (x y : H) (xx : a x x = f x) (yx : a y x = f x) (yy : a y y = f y) :
      f x ≤ f y := by
    have h := pos (y-x)
    rw [map_sub a, LinearMap.sub_apply, map_sub, map_sub, symm x y, xx, yx, yy] at h
    linarith
  exact ⟨cmp v w (sv v hv) (sw v (sub hv)) (sw w hw), cmp w u (sw w hw) (sol w) (sol u)⟩

end
end Arche.Lessons.Astra.ClaimsDevAnaPiecesQuestionTooStiff1.Nested
