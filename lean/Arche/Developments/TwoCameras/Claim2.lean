import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic

/-!
Certificate for the claim `m2` of `dev.ana.deriv.mean-value.two-cameras`, stated in the first pause
of the section "The best line".
-/

set_option autoImplicit false

namespace Arche.Developments.TwoCameras.Claim2

open Filter Topology

/-- The error `r(h)` is small compared with the step: `r(h)/h → 0` if `h → 0`, `h ≠ 0`. -/
def Small (r : ℝ → ℝ) : Prop := Tendsto (fun h => r h / h) (𝓝[≠] 0) (𝓝 0)

/-- An error that is small compared with the step gives the slope. It is enough that the equation
holds for all steps that are close enough to 0. -/
theorem slope_of_error {f r : ℝ → ℝ} {x c : ℝ}
    (e : ∀ᶠ h in 𝓝[≠] 0, f (x + h) = f x + c * h + r h) (hr : Small r) : HasDerivAt f c x := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have := hr.const_add c
  rw [add_zero] at this
  refine this.congr' ?_
  filter_upwards [e, self_mem_nhdsWithin] with h eh hh
  have h0 : h ≠ 0 := hh
  rw [eh, smul_eq_mul]
  field_simp
  ring

/-- The claim `m2`. -/
theorem certificate :
    -- the square, with the error `h²`
    (∀ x h : ℝ, (x + h) ^ 2 = x ^ 2 + 2 * x * h + h ^ 2) ∧
    (∀ h : ℝ, h ≠ 0 → h ^ 2 / h = h) ∧ Small (fun h => h ^ 2) ∧
    -- `1/x`, with the error `h²/(x²(x + h))`
    (∀ x h : ℝ, x ≠ 0 → x + h ≠ 0 →
      1 / (x + h) - 1 / x = -(h / (x * (x + h))) ∧
      h / x ^ 2 - h / (x * (x + h)) = h ^ 2 / (x ^ 2 * (x + h)) ∧
      1 / (x + h) - 1 / x + h / x ^ 2 = h ^ 2 / (x ^ 2 * (x + h))) ∧
    (∀ x : ℝ, x ≠ 0 → Small fun h => h ^ 2 / (x ^ 2 * (x + h))) ∧
    -- the slopes
    (∀ x : ℝ, HasDerivAt (fun x => x ^ 2) (2 * x) x) ∧
    (∀ x : ℝ, x ≠ 0 → HasDerivAt (fun x => 1 / x) (-(1 / x ^ 2)) x) := by
  have to0 : Tendsto (fun h : ℝ => h) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have q : ∀ h : ℝ, h ≠ 0 → h ^ 2 / h = h := fun h hh => by field_simp
  have sq : ∀ x h : ℝ, (x + h) ^ 2 = x ^ 2 + 2 * x * h + h ^ 2 := fun x h => by ring
  have small : Small fun h => h ^ 2 :=
    to0.congr' (eventually_mem_nhdsWithin.mono fun h hh => (q h hh).symm)
  have inv : ∀ x h : ℝ, x ≠ 0 → x + h ≠ 0 →
      1 / (x + h) - 1 / x = -(h / (x * (x + h))) ∧
      h / x ^ 2 - h / (x * (x + h)) = h ^ 2 / (x ^ 2 * (x + h)) ∧
      1 / (x + h) - 1 / x + h / x ^ 2 = h ^ 2 / (x ^ 2 * (x + h)) := by
    intro x h hx hh
    refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring
  have small' : ∀ x : ℝ, x ≠ 0 → Small fun h => h ^ 2 / (x ^ 2 * (x + h)) := by
    intro x hx
    have d : Tendsto (fun h : ℝ => x ^ 2 * (x + h)) (𝓝[≠] 0) (𝓝 (x ^ 2 * (x + 0))) :=
      (to0.const_add x).const_mul _
    have := to0.div d (by rw [add_zero]; positivity)
    rw [zero_div] at this
    refine this.congr' (eventually_mem_nhdsWithin.mono fun h hh => ?_)
    have h0 : h ≠ 0 := hh
    simp only [Pi.div_apply]
    rw [div_right_comm, q h h0]
  refine ⟨sq, q, small, inv, small', fun x => slope_of_error (.of_forall (sq x)) small,
    fun x hx => slope_of_error ?_ (small' x hx)⟩
  have near : ∀ᶠ h in 𝓝[≠] (0 : ℝ), x + h ≠ 0 :=
    (to0.const_add x).eventually_ne (by rwa [add_zero])
  filter_upwards [near] with h hh
  rw [← (inv x h hx hh).2.2]
  ring

end Arche.Developments.TwoCameras.Claim2
