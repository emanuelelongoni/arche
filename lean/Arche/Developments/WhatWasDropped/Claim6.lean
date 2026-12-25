import Arche.Developments.WhatWasDropped.Claim4
import Mathlib.Topology.Algebra.MvPolynomial

set_option autoImplicit false

namespace Arche.Developments.WhatWasDropped.Claim6

/-!
Certificate for the claim `m6` of `dev.ana.deriv.newton.what-was-dropped`, stated in the section
"Near enough". The proof is that of the text: near `z` the slope stays away from 0 and `r` stays
bounded.
-/

open Polynomial Filter Topology

/-- The claim `m6`. -/
theorem certificate (f : ℝ[X]) (z : ℝ) (hz : f.eval z = 0) (hn : f.derivative.eval z ≠ 0) :
    ∃ K > 0, ∃ δ > 0,
      -- near `z` the step can be made, and the distance is squared, up to the factor `K`
      (∀ x : ℝ, |x - z| ≤ δ → f.derivative.eval x ≠ 0 ∧ |newton f x - z| ≤ K * |x - z| ^ 2 ∧
        -- and halved at least, if the start is near enough
        (|x - z| ≤ 1 / (2 * K) → |newton f x - z| ≤ |x - z| / 2)) ∧
      -- so from a start that is near enough in both senses the walk arrives
      ∀ x : ℝ, |x - z| ≤ δ → |x - z| ≤ 1 / (2 * K) →
        (∀ n : ℕ, f.derivative.eval ((newton f)^[n] x) ≠ 0 ∧
          |(newton f)^[n + 1] x - z| ≤ K * |(newton f)^[n] x - z| ^ 2) ∧
        Tendsto (fun n => (newton f)^[n] x) atTop (𝓝 z) := by
  obtain ⟨r, hr⟩ := Claim4.exists_rest f
  let R : ℝ → ℝ := fun x => MvPolynomial.eval ![x, z - x] r
  have cR : Continuous R :=
    (MvPolynomial.continuous_eval r).comp (continuous_pi fun i => by
      fin_cases i <;> simp <;> fun_prop)
  let m := |f.derivative.eval z| / 2
  have hm : 0 < m := half_pos (abs_pos.2 hn)
  let M := |R z| + 1
  have hM : 0 < M := by positivity
  have near : ∀ᶠ x in 𝓝 z, m < |f.derivative.eval x| ∧ |R x| < M :=
    (f.derivative.continuous.abs.continuousAt.eventually
      (lt_mem_nhds (half_lt_self (abs_pos.2 hn)))).and
      (cR.abs.continuousAt.eventually (gt_mem_nhds (lt_add_one _)))
  obtain ⟨δ, hδ, hb⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 near
  have K0 : 0 < M / m := div_pos hM hm
  have one (x : ℝ) (hx : |x - z| ≤ δ) : f.derivative.eval x ≠ 0 ∧
      |newton f x - z| ≤ M / m * |x - z| ^ 2 ∧
      (|x - z| ≤ 1 / (2 * (M / m)) → |newton f x - z| ≤ |x - z| / 2) := by
    obtain ⟨h1, h2⟩ := hb (show x ∈ Metric.closedBall z δ by rwa [Metric.mem_closedBall, Real.dist_eq])
    have ne : f.derivative.eval x ≠ 0 := abs_pos.1 (hm.trans h1)
    have sq : |newton f x - z| ≤ M / m * |x - z| ^ 2 := by
      rw [Claim4.distance hr hz ne, abs_mul, abs_div, abs_pow]
      exact mul_le_mul_of_nonneg_right (div_le_div₀ hM.le h2.le hm h1.le) (by positivity)
    refine ⟨ne, sq, fun h => sq.trans ?_⟩
    have half : M / m * |x - z| ≤ 1 / 2 := by
      calc M / m * |x - z| ≤ M / m * (1 / (2 * (M / m))) := by gcongr
        _ = 1 / 2 := by field_simp
    nlinarith [abs_nonneg (x - z)]
  refine ⟨M / m, K0, δ, hδ, one, fun x h1 h2 => ?_⟩
  have stay (n : ℕ) : |(newton f)^[n] x - z| ≤ δ ∧ |(newton f)^[n] x - z| ≤ 1 / (2 * (M / m)) := by
    induction n with
    | zero => exact ⟨h1, h2⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have h := (one _ ih.1).2.2 ih.2
      have p := abs_nonneg ((newton f)^[n] x - z)
      exact ⟨by linarith [ih.1], by linarith [ih.2]⟩
  refine ⟨fun n => ?_, ?_⟩
  · rw [Function.iterate_succ_apply']
    exact ⟨(one _ (stay n).1).1, (one _ (stay n).1).2.1⟩
  · rw [tendsto_iff_dist_tendsto_zero]
    refine tendsto_of_shrinking (q := 1 / 2) (by norm_num) (by norm_num) (fun n => dist_nonneg) fun n => ?_
    rw [Function.iterate_succ_apply', Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
    linarith [(one _ (stay n).1).2.2 (stay n).2]

end Arche.Developments.WhatWasDropped.Claim6
