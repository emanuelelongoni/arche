import Arche.Lessons.First.W5Exchange.Logarithm

set_option autoImplicit false

open Set Filter Topology MeasureTheory

namespace Arche.Developments.StairsAndDiagonal.Claim9

/-!
Certificate for the claim `m9` of `dev.ana.exchange.derivative.stairs-and-diagonal`. The integral
is differentiated with the theorem `ana.exchange.parameter`, as in the certificate of
`x.ana.exchange.logarithm`, whose lemmas are used.
-/

open Arche.Lessons.First.W5Exchange

/-- The function of the problem: `0` at `x = 0`, `t` at `x = 1`, and `(x ^ t - 1) / ln x` at the
other `x`. -/
noncomputable def f (t x : ℝ) : ℝ :=
  if x = 0 then 0 else if x = 1 then t else (x ^ t - 1) / Real.log x

/-- The integral with the parameter `t`. -/
noncomputable def F (t : ℝ) : ℝ := ∫ x in (0 : ℝ)..1, f t x

/-- The claim `m9`. -/
theorem certificate :
    -- the function and its slope in `t`, which is `x ^ t`, are continuous in both variables
    (ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (Ioi 0 ×ˢ Icc 0 1) ∧
      ContinuousOn (fun p : ℝ × ℝ => p.2 ^ p.1) (Ioi (0 : ℝ) ×ˢ Icc (0 : ℝ) 1) ∧
      ∀ t > 0, ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s => f s x) (x ^ t) t) ∧
    -- 1. the slope of `F`
    (∀ t > 0, HasDerivAt F (∫ x in (0 : ℝ)..1, x ^ t) t ∧
      ∫ x in (0 : ℝ)..1, x ^ t = 1 / (t + 1)) ∧
    -- 2. the function as an integral over the exponent, the bounds, and `F(t) → 0` for `t → 0`
    (∀ t > 0, ∀ x ∈ Ioo (0 : ℝ) 1, (x ^ t - 1) / Real.log x = ∫ u in (0 : ℝ)..t, x ^ u) ∧
    (∀ t > 0, (∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f t x ∧ f t x ≤ t) ∧ 0 ≤ F t ∧ F t ≤ t) ∧
    Tendsto F (𝓝[>] 0) (𝓝 0) ∧
    -- 3. the value, and the number that was wanted
    (∀ t > 0, F t = Real.log (t + 1)) ∧
    F 1 = Real.log 2 ∧ ∫ x in (0 : ℝ)..1, (x - 1) / Real.log x = Real.log 2 := by
  obtain ⟨⟨c, d⟩, hF, b, v, v1, w⟩ := Logarithm.logarithm
  have int (t : ℝ) (ht : 0 < t) : ∫ x in (0 : ℝ)..1, x ^ t = 1 / (t + 1) := by
    rw [integral_rpow (Or.inl (by linarith)), Real.one_rpow, Real.zero_rpow (by linarith),
      sub_zero]
  refine ⟨⟨c, Logarithm.power_continuousOn, d⟩, fun t ht => ⟨int t ht ▸ hF t ht, int t ht⟩,
    fun t _ x hx => ?_, fun t ht => ⟨b t ht, Logarithm.F_bounds ht⟩, ?_, v, v1, w⟩
  · rw [← Logarithm.f_eq_integral t hx.1, Logarithm.f_of_ne hx.1.ne' hx.2.ne]
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0)) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with s hs using (Logarithm.F_bounds hs).1
    · filter_upwards [self_mem_nhdsWithin] with s hs using (Logarithm.F_bounds hs).2

end Arche.Developments.StairsAndDiagonal.Claim9
