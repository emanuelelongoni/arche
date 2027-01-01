import Arche.Developments.FogOnTheMountain.Claim5

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevAnaLinearisePartialsFogOnTheMountain1.Sine

open Filter Topology
open Arche.Developments.FogOnTheMountain.Claim5

noncomputable def f (z : ℝ × ℝ) : ℝ := g z.1

def Result : Prop :=
  (∀ y : ℝ, f (0, y) = 0) ∧
  (∀ x y : ℝ, x ≠ 0 → f (x, y) = x ^ 2 * Real.sin (1 / x)) ∧
  HasDerivAt (fun x : ℝ => f (x, 0)) 0 0 ∧
  HasDerivAt (fun y : ℝ => f (0, y)) 0 0 ∧
  (∀ h k : ℝ, (h, k) ≠ (0, 0) →
    |(f (h, k) - h * 0 - k * 0) / Real.sqrt (h ^ 2 + k ^ 2)| ≤ |h|) ∧
  DifferentiableAt ℝ f (0, 0) ∧
  (∀ z : ℝ × ℝ, DifferentiableAt ℝ (fun x : ℝ => f (x, z.2)) z.1) ∧
  ¬ ∃ l : ℝ, Tendsto (fun z : ℝ × ℝ => deriv (fun x : ℝ => f (x, z.2)) z.1)
    (𝓝[≠] (0, 0)) (𝓝 l)

theorem certificate : Result := by
  refine ⟨fun y => by simp [f, g], fun x y hx => by simp [f, g, hx], slope_zero,
    hasDerivAt_const (0 : ℝ) (g 0), ?_, ?_, ?_, ?_⟩
  · intro h k _
    simp only [mul_zero, sub_zero, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    by_cases hh : h = 0
    · simp [hh, f, g]
    have hs : |h| ≤ Real.sqrt (h ^ 2 + k ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    apply (div_le_iff₀ ((abs_pos.mpr hh).trans_le hs)).mpr
    exact (g_le h).trans (by simpa [sq] using mul_le_mul_of_nonneg_left hs (abs_nonneg h))
  · exact slope_zero.differentiableAt.comp (0, 0) differentiableAt_fst
  · intro z
    change DifferentiableAt ℝ g z.1
    by_cases hz : z.1 = 0
    · rw [hz]; exact slope_zero.differentiableAt
    exact (slope_away hz).differentiableAt
  · rintro ⟨l, hl⟩
    have line : Tendsto (fun x : ℝ => (x, (0 : ℝ))) (𝓝[≠] 0) (𝓝[≠] (0, 0)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · exact ((continuous_id.prodMk (continuous_const (y := (0 : ℝ)))).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact fun e => hx (congrArg Prod.fst e)
    change Tendsto (fun z : ℝ × ℝ => deriv g z.1) (𝓝[≠] (0, 0)) (𝓝 l) at hl
    have ht := hl.comp line
    simp only [Function.comp_def] at ht
    exact Arche.Developments.FogOnTheMountain.Claim5.certificate.2.2.1 ⟨l, ht⟩

end Arche.Lessons.Astra.ClaimsDevAnaLinearisePartialsFogOnTheMountain1.Sine
