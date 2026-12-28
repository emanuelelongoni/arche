import Mathlib

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsDevAnaPiecesQuestionTooStiff2.Load
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {a : H →ₗ[ℝ] H →ₗ[ℝ] ℝ} {f : H →L[ℝ] ℝ}
  {V W : Submodule ℝ H} {u v t : H}

/-- The two Galerkin conditions, without any dependence on the dimension. -/
def Solves (a : H →ₗ[ℝ] H →ₗ[ℝ] ℝ) (f : H →L[ℝ] ℝ)
    (V : Submodule ℝ H) (v : H) : Prop :=
  v ∈ V ∧ ∀ x ∈ V, a v x = f x

lemma square (sym : ∀ x y, a x y = a y x) (hu : ∀ x, a u x = f x)
    (hv : Solves a f V v) : f u - f v = a (u-v) (u-v) := by
  rw [map_sub, map_sub a, LinearMap.sub_apply, LinearMap.sub_apply, sym v u, hu, hu, hv.2 v hv.1]
  ring

theorem fromBelow (sym : ∀ x y, a x y = a y x) (pos : ∀ x, 0 ≤ a x x)
    (hu : ∀ x, a u x = f x) (hv : Solves a f V v) (ht : Solves a f W t)
    (value : f v = 0.34) (energy : a (u-v) (u-v) = 0.01)
    (half : Real.sqrt (a (u-t) (u-t)) = Real.sqrt (a (u-v) (u-v)) / 2) :
    f u = 0.35 ∧ f u - f t = 0.0025 ∧ f t = 0.3475 := by
  have h := congrArg (fun x : ℝ => x^2) half
  rw [div_pow, Real.sq_sqrt (pos _), Real.sq_sqrt (pos _)] at h
  have h₁ := square sym hu hv
  have h₂ := square sym hu ht
  constructor
  · linarith
  constructor <;> linarith

end
end Arche.Lessons.Astra.ClaimsDevAnaPiecesQuestionTooStiff2.Load
