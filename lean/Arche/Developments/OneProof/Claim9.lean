import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.OneProof.Claim9

/-!
Certificate for the claim `m9` of `dev.ana.contract.banach.one-proof-many-spaces`, stated in the
note "What is needed?".
-/

open Set Filter Topology Real Function

/-- `x + 2x² sin(1/x)`. In Lean `1/0 = 0`, so the value at `0` is `0`, as the text wants it. -/
noncomputable def h (x : ℝ) : ℝ := x + 2 * x ^ 2 * sin (1 / x)

theorem h_zero : h 0 = 0 := by simp [h]

/-- The slope away from `0`. -/
theorem slope {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt h (1 + 4 * x * sin (1 / x) - 2 * cos (1 / x)) x := by
  have i : HasDerivAt (fun x : ℝ => 1 / x) (-(x ^ 2)⁻¹) x := by
    simpa only [one_div] using hasDerivAt_inv hx
  have := (hasDerivAt_id' x).fun_add (((hasDerivAt_pow 2 x).const_mul 2).fun_mul i.sin)
  refine this.congr_deriv ?_
  field_simp
  ring

/-- The slope at `0`. -/
theorem slope_zero : HasDerivAt h 1 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have z : Tendsto (fun x : ℝ => 2 * |x|) (𝓝[≠] 0) (𝓝 0) := by
    have : Continuous fun x : ℝ => 2 * |x| := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    ?_ z)
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx : x ≠ 0 := hx
  have e : _root_.slope h 0 x - 1 = 2 * x * sin (1 / x) := by
    rw [slope_def_field, h_zero, h]
    field_simp
    ring
  rw [Real.dist_eq, e, abs_mul, abs_mul, abs_two]
  exact mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)

/-- In every neighbourhood of `0` there is a point where the slope is `-1`, and one where it is
`3`. -/
theorem both {ε : ℝ} (he : 0 < ε) :
    (∃ x ∈ Ioo 0 ε, HasDerivAt h (-1) x) ∧ ∃ x ∈ Ioo 0 ε, HasDerivAt h 3 x := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have k0 : (0 : ℝ) < k := (by positivity : 0 < 1 / ε).trans hk
  have big (t : ℝ) (ht : (k : ℝ) < t) : 1 / t ∈ Ioo 0 ε := by
    have t0 := k0.trans ht
    exact ⟨by positivity, (one_div_lt he t0).1 (hk.trans ht)⟩
  have p := two_le_pi
  have one : (k : ℝ) < k * (2 * π) := by nlinarith
  have two : (k : ℝ) < k * (2 * π) + π := by linarith
  refine ⟨⟨_, big _ one, (slope (big _ one).1.ne').congr_deriv ?_⟩,
    ⟨_, big _ two, (slope (big _ two).1.ne').congr_deriv ?_⟩⟩
  · rw [one_div_one_div, cos_nat_mul_two_pi, show (k : ℝ) * (2 * π) = (2 * k : ℕ) * π by
      push_cast; ring, sin_nat_mul_pi]
    norm_num
  · rw [one_div_one_div, cos_add_pi, cos_nat_mul_two_pi, sin_add_pi,
      show (k : ℝ) * (2 * π) = (2 * k : ℕ) * π by push_cast; ring, sin_nat_mul_pi]
    norm_num

/-- The claim `m9`. -/
theorem certificate :
    -- the cube is a bijection, and its inverse has no slope at `0`
    (Bijective (fun x : ℝ => x ^ 3) ∧
      ∀ g : ℝ → ℝ, LeftInverse g (fun x => x ^ 3) → RightInverse g (fun x => x ^ 3) →
        ¬ DifferentiableAt ℝ g 0) ∧
    -- `h` has the value `0` at `0`, slopes everywhere, and the slope `1` at `0`
    (h 0 = 0 ∧ Differentiable ℝ h ∧ deriv h 0 = 1) ∧
    -- in every neighbourhood of `0` its slope takes positive and negative values
    (∀ V ∈ 𝓝 (0 : ℝ), (∃ x ∈ V, 0 < deriv h x) ∧ ∃ x ∈ V, deriv h x < 0) ∧
    -- more exactly, there is a point with the slope `-1` in it, and one with the slope `3`
    (∀ V ∈ 𝓝 (0 : ℝ), (∃ x ∈ V, HasDerivAt h (-1) x) ∧ ∃ x ∈ V, HasDerivAt h 3 x) ∧
    -- and it is not injective there
    ∀ V ∈ 𝓝 (0 : ℝ), ¬ InjOn h V := by
  have diff : Differentiable ℝ h := fun x => by
    rcases eq_or_ne x 0 with rfl | hx
    · exact slope_zero.differentiableAt
    · exact (slope hx).differentiableAt
  refine ⟨⟨?_, fun g left _ dg => ?_⟩, ⟨h_zero, diff, slope_zero.deriv⟩, fun V hV => ?_,
    fun V hV => ?_, fun V hV inj => ?_⟩
  · have odd : Odd 3 := by decide
    refine ⟨odd.strictMono_pow.injective, fun y => ?_⟩
    have b : ContinuousOn (fun x : ℝ => x ^ 3) (Icc (-(1 + |y|)) (1 + |y|)) := by fun_prop
    have n := abs_nonneg y
    have c : 1 + |y| ≤ (1 + |y|) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc (by linarith) b
      (show y ∈ Icc ((-(1 + |y|)) ^ 3) ((1 + |y|) ^ 3) from
        ⟨by rw [odd.neg_pow]; linarith [neg_abs_le y], by linarith [le_abs_self y]⟩)
    exact ⟨x, hx⟩
  · -- the chain rule would give `slope · 0 = 1`
    have c : HasDerivAt (fun x : ℝ => x ^ 3) 0 0 := by simpa using hasDerivAt_pow 3 (0 : ℝ)
    have dg' : HasDerivAt g (deriv g 0) ((fun x : ℝ => x ^ 3) 0) := by simpa using dg.hasDerivAt
    have comp := dg'.comp 0 c
    rw [left.comp_eq_id, mul_zero] at comp
    exact zero_ne_one (comp.unique (hasDerivAt_id 0))
  · obtain ⟨ε, he, sub⟩ := Metric.mem_nhds_iff.1 hV
    have s : Ioo 0 ε ⊆ V := fun x hx => sub (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx.1]
      exact hx.2)
    obtain ⟨⟨x, hx, dx⟩, ⟨y, hy, dy⟩⟩ := both he
    exact ⟨⟨y, s hy, by rw [dy.deriv]; norm_num⟩, ⟨x, s hx, by rw [dx.deriv]; norm_num⟩⟩
  · obtain ⟨ε, he, sub⟩ := Metric.mem_nhds_iff.1 hV
    have s : Ioo 0 ε ⊆ V := fun x hx => sub (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx.1]
      exact hx.2)
    obtain ⟨⟨x, hx, dx⟩, ⟨y, hy, dy⟩⟩ := both he
    exact ⟨⟨x, s hx, dx⟩, ⟨y, s hy, dy⟩⟩
  · obtain ⟨ε, he, sub⟩ := Metric.mem_nhds_iff.1 hV
    have s : Ioo 0 ε ⊆ V := fun x hx => sub (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx.1]
      exact hx.2)
    obtain ⟨⟨x, hx, dx⟩, ⟨y, hy, dy⟩⟩ := both he
    rcases ContinuousOn.strictMonoOn_of_injOn_Ioo he diff.continuous.continuousOn (inj.mono s)
      with m | m
    · have := m.monotoneOn.derivWithin_nonneg (x := x)
      rw [derivWithin_of_isOpen isOpen_Ioo hx, dx.deriv] at this
      norm_num at this
    · have := m.antitoneOn.derivWithin_nonpos (x := y)
      rw [derivWithin_of_isOpen isOpen_Ioo hy, dy.deriv] at this
      norm_num at this

end Arche.Developments.OneProof.Claim9
