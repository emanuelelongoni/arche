import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevAnaOdeStabilityWorseBeforeBetter3.Nonpositive

open Filter Real

def Sol (c g : ℝ) (x y : ℝ → ℝ) : Prop :=
  ∀ t, HasDerivAt x (-x t + c * y t) t ∧ HasDerivAt y (-g * y t) t

/-- A growing solution defeats every positive definite quadratic form when g < 0.
At g = 0 every nonzero second component forces divergence from any starting time. -/
def Cases (c g : ℝ) : Prop :=
  (g < 0 → ∃ x y : ℝ → ℝ, Sol c g x y ∧ (∀ t, (x t, y t) ≠ (0, 0)) ∧
    ∀ Q : QuadraticForm ℝ (ℝ × ℝ), (∀ v, v ≠ 0 → 0 < Q v) →
      StrictMono (fun t => Q (x t, y t)) ∧
      ∀ t, 0 < deriv (fun s => Q (x s, y s)) t) ∧
  (g = 0 → ∀ x y, Sol c g x y → y 0 ≠ 0 → ∀ a : ℝ,
    Tendsto (fun b => ∫ t in a..b, x t ^ 2 + y t ^ 2) atTop atTop)

theorem cases_proof (c g : ℝ) : Cases c g := by
  constructor
  · intro hg
    -- (c, 1-g) is an eigenvector for the positive eigenvalue -g.
    let u := fun t : ℝ => exp (-g * t)
    have du (t : ℝ) : HasDerivAt u (-g * u t) t := by
      simpa [u, mul_comm] using ((hasDerivAt_id' t).const_mul (-g)).exp
    have hu (t : ℝ) : 0 < u t := exp_pos _
    have hg' : 0 < 1 - g := by linarith
    refine ⟨fun t => u t * c, fun t => u t * (1 - g), fun t => ?_, fun t => ?_, fun Q hQ => ?_⟩
    · constructor
      · exact ((du t).mul_const c).congr_deriv (by ring)
      · exact ((du t).mul_const (1 - g)).congr_deriv (by ring)
    · exact fun h => (mul_pos (hu t) hg').ne' (congrArg Prod.snd h)
    · have hq := hQ (c, 1 - g) (fun h => hg'.ne' (congrArg Prod.snd h))
      have form : (fun t => Q (u t * c, u t * (1 - g))) =
          fun t => u t * u t * Q (c, 1 - g) := by
        funext t
        exact Q.map_smul (u t) (c, 1 - g)
      rw [form]
      suffices h : ∀ t, 0 < deriv (fun s => u s * u s * Q (c, 1 - g)) t from
        ⟨strictMono_of_deriv_pos h, h⟩
      intro t
      rw [(((du t).fun_mul (du t)).mul_const (Q (c, 1 - g))).deriv]
      have := hu t
      have := neg_pos.mpr hg
      positivity
  · rintro rfl x y h hy a
    have const (t : ℝ) : y t = y 0 :=
      is_const_of_deriv_eq_zero (fun s => (h s).2.differentiableAt)
        (fun s => by rw [(h s).2.deriv]; ring) t 0
    have cx : Continuous x := continuous_iff_continuousAt.mpr fun t => (h t).1.continuousAt
    have cy : Continuous y := continuous_iff_continuousAt.mpr fun t => (h t).2.continuousAt
    have growth : Tendsto (fun b : ℝ => (b - a) * y 0 ^ 2) atTop atTop := by
      simp only [sub_eq_add_neg]
      exact (tendsto_atTop_add_const_right _ (-a) tendsto_id).atTop_mul_const (by positivity)
    refine tendsto_atTop_mono' atTop ?_ growth
    filter_upwards [eventually_ge_atTop a] with b hb
    calc
      (b - a) * y 0 ^ 2 = ∫ _t in a..b, y 0 ^ 2 := by simp
      _ ≤ _ := intervalIntegral.integral_mono_on hb intervalIntegrable_const
        (((cx.pow 2).add (cy.pow 2)).intervalIntegrable _ _)
        (fun t _ => by rw [Pi.add_apply, Pi.pow_apply, Pi.pow_apply, const t]; exact le_add_of_nonneg_left (sq_nonneg _))

end Arche.Lessons.Astra.ClaimsDevAnaOdeStabilityWorseBeforeBetter3.Nonpositive
