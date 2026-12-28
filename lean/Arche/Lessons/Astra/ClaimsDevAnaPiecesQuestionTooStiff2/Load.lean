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

theorem product (bound : ∀ x y, |a x y| ≤ 2 * ‖x‖ * ‖y‖)
    (hu : ∀ x, a u x = f x) (hv : Solves a f V v)
    (ℓ : H →L[ℝ] ℝ) (z w : H) (hz : ∀ x, a x z = ℓ x) (hw : w ∈ V)
    (he : ‖u-v‖ ≤ 0.01) (hd : ‖z-w‖ ≤ 0.03) :
    |ℓ u - ℓ v| ≤ 0.0006 ∧
    2 * (0.01/2 : ℝ) * (0.03/2) = 0.0006/4 ∧
    (∀ x y : ℝ, 2 * (x/2) * (y/2) = (2*x*y)/4) := by
  have zero : a (u-v) w = 0 := by
    rw [map_sub a, LinearMap.sub_apply, hu, hv.2 w hw, sub_self]
  refine ⟨?_, by norm_num, fun x y => by ring⟩
  calc
    _ = |a (u-v) (z-w)| := by rw [map_sub (a (u-v)), zero, sub_zero, hz, map_sub]
    _ ≤ 2 * ‖u-v‖ * ‖z-w‖ := bound _ _
    _ ≤ 2 * (0.01 : ℝ) * 0.03 := by gcongr
    _ = _ := by norm_num

lemma monotoneLoad (sym : ∀ x y, a x y = a y x) (pos : ∀ x, 0 ≤ a x x)
    (hu : ∀ x, a u x = f x) (hv : Solves a f V v) (ht : Solves a f W t)
    (sub : V ≤ W) : f v ≤ f u ∧ f v ≤ f t := by
  constructor
  · exact sub_nonneg.mp ((square sym hu hv).symm ▸ pos (u-v) : 0 ≤ f u - f v)
  · have eq : a (t-v) (t-v) = f t - f v := by
      rw [map_sub, map_sub a, LinearMap.sub_apply, LinearMap.sub_apply, sym v t,
        ht.2 t ht.1, ht.2 v (sub hv.1), hv.2 v hv.1]
      ring
    exact sub_nonneg.mp (eq ▸ pos (t-v) : 0 ≤ f t - f v)

/-- On the real line take the zero space and the full space. The identity
load and its negative as a question refute option three. Zero load refutes
option four even for a strict inclusion. -/
theorem finerSpace :
    (∀ (a : H →ₗ[ℝ] H →ₗ[ℝ] ℝ) (f : H →L[ℝ] ℝ) (V W : Submodule ℝ H) (u v t : H),
      (∀ x y, a x y = a y x) → (∀ x, 0 ≤ a x x) → (∀ x, a u x = f x) →
      Solves a f V v → Solves a f W t → V ≤ W → f v ≤ f u ∧ f v ≤ f t) ∧
    (let b := LinearMap.mul ℝ ℝ
     let g := ContinuousLinearMap.id ℝ ℝ
     let U : Submodule ℝ ℝ := ⊥
     let T : Submodule ℝ ℝ := ⊤
     (∀ x y, b x y = b y x) ∧ (∀ x y, |b x y| ≤ 1 * ‖x‖ * ‖y‖) ∧
     (∀ x, 1 * ‖x‖^2 ≤ b x x) ∧ U < T ∧
     (∀ x, b 1 x = g x) ∧ Solves b g U 0 ∧ Solves b g T 1 ∧
     (∃ ℓ : ℝ →L[ℝ] ℝ, ℓ 1 < ℓ 0) ∧
     (∀ x, b 0 x = (0 : ℝ →L[ℝ] ℝ) x) ∧ Solves b 0 U 0 ∧ Solves b 0 T 0 ∧
     ¬ (0 : ℝ →L[ℝ] ℝ) 0 < (0 : ℝ →L[ℝ] ℝ) 0) := by
  refine ⟨fun _ _ _ _ _ _ _ => monotoneLoad, ?_⟩
  refine ⟨fun x y => mul_comm x y, ?_, ?_, bot_lt_top, ?_, ?_, ?_,
    ⟨-ContinuousLinearMap.id ℝ ℝ, by simp⟩, ?_, ?_, ?_, lt_irrefl _⟩
  · intro x y
    simp [abs_mul, Real.norm_eq_abs]
  · intro x
    simp [Real.norm_eq_abs, sq]
  all_goals simp [Solves]

end
end Arche.Lessons.Astra.ClaimsDevAnaPiecesQuestionTooStiff2.Load
