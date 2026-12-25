import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

set_option autoImplicit false

/-!
Certificate for the claim `m5` of `dev.ana.linearise.partials.fog-on-the-mountain`, stated in the
margin note on the sine.
-/

namespace Arche.Developments.FogOnTheMountain.Claim5

open Filter Topology

/-- `x² sin(1/x)`, with the value `0` at `0`. -/
noncomputable def g (x : ℝ) : ℝ := if x = 0 then 0 else x ^ 2 * Real.sin (1 / x)

theorem g_le (x : ℝ) : |g x| ≤ x ^ 2 := by
  unfold g
  split_ifs with h
  · simp [h]
  · rw [abs_mul, abs_of_nonneg (sq_nonneg x)]
    exact mul_le_of_le_one_right (sq_nonneg x) (Real.abs_sin_le_one _)

theorem slope_zero : HasDerivAt g 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine squeeze_zero_norm (a := fun t : ℝ => |t|) (fun t => ?_) ?_
  · have h0 : g 0 = 0 := by simp [g]
    rcases eq_or_ne t 0 with rfl | ht
    · simp
    rw [zero_add, h0, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv,
      inv_mul_le_iff₀ (abs_pos.mpr ht), abs_mul_abs_self, ← pow_two]
    exact g_le t
  · simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds

theorem slope_away {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt g (2 * x * Real.sin (1 / x) - Real.cos (1 / x)) x := by
  have h1 : HasDerivAt (fun x : ℝ => 1 / x) (-(x ^ 2)⁻¹) x := by
    simpa only [one_div] using hasDerivAt_inv hx
  have h2 := (hasDerivAt_pow 2 x).fun_mul h1.sin
  have e : g =ᶠ[𝓝 x] fun x => x ^ 2 * Real.sin (1 / x) :=
    (isOpen_ne.eventually_mem hx).mono fun y hy => ite_eq_right hy
  refine (h2.congr_of_eventuallyEq e).congr_deriv ?_
  push_cast
  field_simp
  ring

/-- Along points `1 / u n` with `sin (u n) = 0` and `cos (u n) = c` the slope is `-c`. -/
theorem along {l c : ℝ} {u : ℕ → ℝ}
    (h : Tendsto (fun x : ℝ => 2 * x * Real.sin (1 / x) - Real.cos (1 / x)) (𝓝[≠] 0) (𝓝 l))
    (hu : Tendsto u atTop atTop) (hs : ∀ n, Real.sin (u n) = 0) (hc : ∀ n, Real.cos (u n) = c) :
    l = -c := by
  have p : Tendsto (fun n => (u n)⁻¹) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp hu,
      (hu.eventually_gt_atTop 0).mono fun n hn => inv_ne_zero hn.ne'⟩
  refine tendsto_nhds_unique (h.comp p) (tendsto_const_nhds.congr fun n => ?_)
  simp [hs, hc]

/-- The claim `m5`. -/
theorem certificate :
    HasDerivAt g 0 0 ∧
    (∀ x : ℝ, x ≠ 0 → HasDerivAt g (2 * x * Real.sin (1 / x) - Real.cos (1 / x)) x) ∧
    -- the slope has no limit at `0`, so it is not continuous there
    (¬ ∃ l : ℝ, Tendsto (deriv g) (𝓝[≠] 0) (𝓝 l)) ∧
    (¬ ∃ l : ℝ, Tendsto (fun x : ℝ => 2 * x * Real.sin (1 / x) - Real.cos (1 / x))
      (𝓝[≠] 0) (𝓝 l)) ∧
    ¬ ContinuousAt (deriv g) 0 := by
  have no : ¬ ∃ l : ℝ, Tendsto (fun x : ℝ => 2 * x * Real.sin (1 / x) - Real.cos (1 / x))
      (𝓝[≠] 0) (𝓝 l) := by
    rintro ⟨l, h⟩
    have t : Tendsto (fun n : ℕ => (n : ℝ) * (2 * Real.pi)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const Real.two_pi_pos
    have h1 := along (c := 1) h t
      (fun n => by simpa using Real.sin_add_nat_mul_two_pi 0 n)
      (fun n => by simp)
    have h2 := along (c := -1) h (tendsto_atTop_add_const_left _ Real.pi t)
      (fun n => by rw [Real.sin_add_nat_mul_two_pi, Real.sin_pi])
      (fun n => by rw [Real.cos_add_nat_mul_two_pi, Real.cos_pi])
    linarith
  have no' : ¬ ∃ l : ℝ, Tendsto (deriv g) (𝓝[≠] 0) (𝓝 l) := fun ⟨l, h⟩ =>
    no ⟨l, h.congr' (eventually_mem_nhdsWithin.mono fun _ hx => (slope_away hx).deriv)⟩
  exact ⟨slope_zero, fun x => slope_away, no', no,
    fun h => no' ⟨_, h.tendsto.mono_left nhdsWithin_le_nhds⟩⟩

end Arche.Developments.FogOnTheMountain.Claim5
