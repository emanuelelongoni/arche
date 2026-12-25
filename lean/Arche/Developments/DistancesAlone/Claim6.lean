import Arche.Developments.DistancesAlone.Basic

set_option autoImplicit false

namespace Arche.Developments.DistancesAlone.Claim6

/-!
Certificate for the claim `m6` of `dev.ana.near.limits.distances-alone`, stated in
the pause on the square root.
-/

open Filter Topology
open Arche.Lessons.First.W5Near.PowersOfTwo Arche.Lessons.First.W5Near.SameLimits

/-- The first estimate of the pause. -/
theorem estimate {x y : ℝ} (hy : 0 ≤ y) (h : y ≤ x) :
    (√x - √y) ^ 2 ≤ (√x - √y) * (√x + √y) ∧ (√x - √y) * (√x + √y) = x - y := by
  have hx := hy.trans h
  have m := Real.sqrt_le_sqrt h
  constructor
  · nlinarith [Real.sqrt_nonneg y]
  · nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy]

/-- `δ = ε²` serves for all pairs. -/
theorem delta {x y ε : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hε : 0 < ε) (h : |x - y| < ε ^ 2) :
    |√x - √y| < ε := by
  wlog hyx : y ≤ x generalizing x y
  · rw [abs_sub_comm] at h ⊢
    exact this hy hx h (le_of_not_ge hyx)
  · refine abs_lt_of_sq_lt_sq ?_ hε.le
    obtain ⟨h1, h2⟩ := estimate hy hyx
    linarith [le_abs_self (x - y)]

theorem factor {x : ℝ} (hx : 0 < x) : √x - √0 = 1 / √x * (x - 0) := by
  have := Real.sqrt_pos.2 hx
  rw [Real.sqrt_zero, sub_zero, sub_zero, one_div, inv_mul_eq_div, Real.div_sqrt]

/-- `1/√x` exceeds every `L` for a small `x`. -/
theorem steep (L : ℝ) : ∃ x : ℝ, 0 < x ∧ x ≤ 1 ∧ L < 1 / √x := by
  have h : 0 < |L| + 1 := by positivity
  refine ⟨((|L| + 1) ^ 2)⁻¹, by positivity, ?_, ?_⟩
  · refine inv_le_one_of_one_le₀ (one_le_pow₀ ?_)
    linarith [abs_nonneg L]
  · rw [Real.sqrt_inv, Real.sqrt_sq h.le, one_div, inv_inv]
    linarith [le_abs_self L]

/-- The claim `m6`. -/
theorem certificate :
    -- the estimate
    (∀ x y : ℝ, 0 ≤ y → y ≤ x →
      (√x - √y) ^ 2 ≤ (√x - √y) * (√x + √y) ∧ (√x - √y) * (√x + √y) = x - y ∧
      (√x - √y) ^ 2 ≤ x - y) ∧
    -- on `[0,1]` the number `δ = ε²` serves for all pairs, so the root is uniformly continuous
    (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ ε > 0, |x - y| < ε ^ 2 →
      |√x - √y| < ε) ∧
    UnifCont (fun x y : Set.Icc (0 : ℝ) 1 => line x y) line (fun x => √(x : ℝ)) ∧
    -- the factor `1/√x`, which exceeds every `L`
    (∀ x : ℝ, 0 < x → √x - √0 = 1 / √x * (x - 0)) ∧
    (∀ L : ℝ, ∃ x : ℝ, 0 < x ∧ x ≤ 1 ∧ L < 1 / √x ∧ L * (x - 0) < √x - √0) ∧
    √(1 / 10000) - √0 = 100 * (1 / 10000 - 0) ∧
    -- so the root is not a Lipschitz map on `[0,1]`
    ¬ ∃ L : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |√x - √y| ≤ L * |x - y| := by
  have big (L : ℝ) : ∃ x : ℝ, 0 < x ∧ x ≤ 1 ∧ L < 1 / √x ∧ L * (x - 0) < √x - √0 := by
    obtain ⟨x, h0, h1, h⟩ := steep L
    refine ⟨x, h0, h1, h, ?_⟩
    rw [factor h0]
    exact mul_lt_mul_of_pos_right h (by linarith)
  refine ⟨fun x y hy h => ⟨(estimate hy h).1, (estimate hy h).2,
      (estimate hy h).1.trans (estimate hy h).2.le⟩,
    fun x hx y hy ε hε => delta hx.1 hy.1 hε,
    fun ε hε => ⟨ε ^ 2, by positivity, fun x x' => delta x.2.1 x'.2.1 hε⟩,
    fun x => factor, big, ?_, ?_⟩
  · have : √(1 / 10000) = 1 / 100 := by
      rw [show (1 / 10000 : ℝ) = (1 / 100) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [this, Real.sqrt_zero]
    norm_num
  · rintro ⟨L, hL⟩
    obtain ⟨x, h0, h1, -, h⟩ := big L
    have := hL x ⟨h0.le, h1⟩ 0 ⟨le_rfl, zero_le_one⟩
    rw [abs_of_pos (by linarith : (0 : ℝ) < x - 0)] at this
    linarith [le_abs_self (√x - √0)]

end Arche.Developments.DistancesAlone.Claim6
