import Arche.Lessons.RiemannIntegral.Fundamental

namespace Arche.Lessons.Astra.ClaimsAnaIntegralFundamentalTwo1.Reciprocals

open Set Filter Topology MeasureTheory

def Works (F : ℝ → ℝ) : Prop :=
  (∀ x ∈ Icc (1:ℝ) 2, HasDerivAt F (1 / x) x) ∧
  (∫ x : ℝ in (1:ℝ)..2, 1 / x) = F 2 - F 1

theorem which_antiderivative :
    Works Real.log ∧ Works (fun x => Real.log (5*x)) ∧ Works (fun x => Real.log x + 3) ∧
    (∀ x ∈ Icc (1:ℝ) 2, HasDerivAt (fun t => 1 / t) (-(1 / x^2)) x) ∧
    ¬ HasDerivAt (fun t : ℝ => -(1 / t^2)) 1 1 ∧
    (∫ x : ℝ in (1:ℝ)..2, 1 / x) < -(1 / (2:ℝ)^2) - -(1 / (1:ℝ)^2) := by
  have int : (∫ x : ℝ in (1:ℝ)..2, 1 / x) = Real.log 2 := by
    rw [integral_one_div_of_pos (by norm_num) (by norm_num), div_one]
  have der (x : ℝ) (hx : x ∈ Icc (1:ℝ) 2) : HasDerivAt Real.log (1 / x) x := by
    simpa using Real.hasDerivAt_log (show x ≠ 0 by linarith [hx.1])
  refine ⟨⟨der, by simp⟩, ⟨?_, ?_⟩, ⟨fun x hx => (der x hx).add_const 3, ?_⟩, ?_, ?_, ?_⟩
  · intro x hx
    have pos : 0 < x := by linarith [hx.1]
    convert ((hasDerivAt_id' x).const_mul (5:ℝ)).log (by dsimp; positivity) using 1
    field_simp
  · dsimp only
    rw [int, Real.log_mul (by norm_num : (5:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0), mul_one]
    ring
  · simp
  · intro x hx
    simpa [neg_div, one_div] using! (hasDerivAt_id' x).inv (show x ≠ 0 by linarith [hx.1])
  · intro h
    have d : HasDerivAt (fun t : ℝ => -(1 / t^2)) 2 1 := by
      simpa [neg_div, one_div] using! (((hasDerivAt_id' (1:ℝ)).pow 2).inv (by norm_num)).neg
    exact (by norm_num : (1:ℝ) ≠ 2) (h.unique d)
  · rw [int]
    linarith [Real.log_two_lt_d9]

/-- Allow arbitrary fillings of the two holes at zero. -/
theorem through_a_hole (F f : ℝ → ℝ)
    (hF : ∀ x, x ≠ 0 → F x = -(1 / x)) (hf : ∀ x, x ≠ 0 → f x = 1 / x^2) :
    (∀ x, x ≠ 0 → HasDerivAt F (1 / x^2) x) ∧
    ¬ ContinuousAt F 0 ∧ ¬ DifferentiableAt ℝ F 0 ∧
    (∀ δ : ℝ, 0 < δ → ∀ M : ℝ, ∃ x ∈ Ioo (0:ℝ) δ, M < f x) ∧
    ¬ RiemannIntegral.Defs.Integrable f (-1) 1 ∧ ¬ IntervalIntegrable f volume (-1) 1 ∧
    F 1 - F (-1) = -2 ∧ (∫ x in (-1:ℝ)..1, f x) ≠ F 1 - F (-1) := by
  have nc : ¬ ContinuousAt F 0 := by
    intro h
    have hl : Tendsto (fun x => x * F x) (𝓝[>] 0) (𝓝 0) := by
      simpa using! (continuousAt_id.mul h).continuousWithinAt (s := Ioi 0) |>.tendsto
    have hr : Tendsto (fun x => x * F x) (𝓝[>] 0) (𝓝 (-1)) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with x hx
      have ne : x ≠ 0 := ne_of_gt hx
      rw [hF x ne]
      field_simp
    exact (by norm_num : (0:ℝ) ≠ -1) (tendsto_nhds_unique hl hr)
  have ni : ¬ IntervalIntegrable f volume (-1) 1 := by
    intro hi
    have hs : IntegrableOn f (Ioo 0 1) := hi.1.mono_set (by
      intro x hx
      exact ⟨by linarith [hx.1], hx.2.le⟩)
    have ht : IntegrableOn (fun x : ℝ => x ^ (-(2:ℝ))) (Ioo 0 1) := by
      refine hs.congr_fun ?_ measurableSet_Ioo
      intro x hx
      dsimp only
      rw [hf x hx.1.ne', Real.rpow_neg hx.1.le, Real.rpow_two, one_div]
    rw [intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num)] at ht
    norm_num at ht
  have ends : F 1 - F (-1) = -2 := by
    rw [hF 1 (by norm_num), hF (-1) (by norm_num)]
    norm_num
  have ub : ∀ δ : ℝ, 0 < δ → ∀ M : ℝ, ∃ x ∈ Ioo (0:ℝ) δ, M < f x := by
    intro δ hd M
    obtain ⟨y, hy⟩ := exists_gt (max δ⁻¹ (max M 1))
    have h₁ := (max_lt_iff.mp hy).1
    obtain ⟨h₂, h₃⟩ := max_lt_iff.mp (max_lt_iff.mp hy).2
    have p : 0 < y := by linarith
    refine ⟨y⁻¹, ⟨by positivity, (inv_lt_comm₀ p hd).mpr h₁⟩, ?_⟩
    rw [hf _ (by positivity), one_div, inv_pow, inv_inv]
    nlinarith
  refine ⟨?_, nc, fun d => nc d.continuousAt, ub, ?_, ni, ends, ?_⟩
  · intro x hx
    have h : HasDerivAt (fun t => -(1 / t)) (1 / x^2) x := by
      simpa [neg_div, one_div] using! ((hasDerivAt_id' x).inv hx).neg
    apply h.congr_of_eventuallyEq
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy using hF y hy
  · intro hi
    obtain ⟨M, hM⟩ := hi.1
    obtain ⟨x, hx, h⟩ := ub 1 zero_lt_one M
    exact h.not_ge ((le_abs_self _).trans (hM x ⟨by linarith [hx.1], hx.2.le⟩))
  · rw [ends, intervalIntegral.integral_undef ni]
    norm_num

end Arche.Lessons.Astra.ClaimsAnaIntegralFundamentalTwo1.Reciprocals
