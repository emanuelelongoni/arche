import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevProbFamiliesDerivativesSlopeIsTheMean2.Corners

open MeasureTheory Filter
open scoped Topology

private lemma flat {x h : ℝ} (hh : 0 < h) (hx : h < |x|) :
    |x + h| + |x - h| - 2 * |x| = 0 := by
  rcases lt_abs.mp hx with hp | hn
  · rw [abs_of_pos (by linarith : 0 < x + h), abs_of_pos (by linarith : 0 < x - h),
        abs_of_pos (by linarith : 0 < x)]
    ring
  · rw [abs_of_neg (by linarith : x + h < 0), abs_of_neg (by linarith : x - h < 0),
        abs_of_neg (by linarith : x < 0)]
    ring

/-- Only the summand with centre θ i has nonzero second difference there. -/
theorem corners {n : ℕ} (θ : Fin n → ℝ) (hi : Function.Injective θ) (hn : ∀ i, θ i ≠ 0)
    (a : Fin n → ℝ) (he : ∀ᵐ x : ℝ ∂volume, ∑ i, a i * (|x| - |x - θ i|) = 0) : a = 0 := by
  have eq : (fun x : ℝ => ∑ i, a i * (|x| - |x - θ i|)) = fun _ => 0 :=
    Measure.eq_of_ae_eq (μ := volume) he (by fun_prop) continuous_const
  have all (x : ℝ) : ∑ i, a i * (|x| - |x - θ i|) = 0 := congrFun eq x
  funext i
  have near : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ j, j ≠ i → h < |θ i - θ j| := by
    refine eventually_all.mpr fun j => ?_
    by_cases hj : j = i
    · simp [hj]
    · have hp := abs_pos.mpr (sub_ne_zero.mpr (hi.ne (Ne.symm hj)))
      exact ((gt_mem_nhds hp).filter_mono nhdsWithin_le_nhds).mono fun _ h _ => h
  have small : ∀ᶠ h in 𝓝[>] (0 : ℝ), h < |θ i| :=
    (gt_mem_nhds (abs_pos.mpr (hn i))).filter_mono nhdsWithin_le_nhds
  obtain ⟨h, hh, hs, hd⟩ :=
    ((show ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h from self_mem_nhdsWithin).and (small.and near)).exists
  have base := flat hh hs
  have sum := congrArg₂ (· - ·) (congrArg₂ (· + ·) (all (θ i + h)) (all (θ i - h)))
    (congrArg (2 * ·) (all (θ i)))
  rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib,
      Finset.sum_eq_single i] at sum
  · rw [add_sub_cancel_left, sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_pos hh,
        abs_zero] at sum
    have z : a i * h = 0 := by linear_combination a i / 2 * base - sum / 2
    exact (mul_eq_zero.mp z).resolve_right hh.ne'
  · intro j _ hj
    rw [add_sub_right_comm (θ i) h (θ j), sub_right_comm (θ i) h (θ j)]
    linear_combination a j * base - a j * flat hh (hd j hj)
  · simp

end Arche.Lessons.Astra.ClaimsDevProbFamiliesDerivativesSlopeIsTheMean2.Corners
