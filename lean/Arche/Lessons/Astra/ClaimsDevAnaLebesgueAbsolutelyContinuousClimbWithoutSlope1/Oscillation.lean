import Arche.Lessons.FourierPointwise.Jordan

open Set Real Filter
open scoped Topology
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaLebesgueAbsolutelyContinuousClimbWithoutSlope1.Oscillation

def wave (x : ℝ) := x^2 * sin (1/x^2)

lemma flat : HasDerivAt wave 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have ht : Tendsto (fun x : ℝ => |x|) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hn : x ≠ 0 := hx
  rw [slope_def_field, show wave 0 = 0 by simp [wave], sub_zero, sub_zero,
    show wave x / x = x * sin (1/x^2) by unfold wave; field_simp, Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)

private def h (n : ℕ) : ℝ := 1 / (π/2 + n*π)
private def x (n : ℕ) : ℝ := √(h n)

private lemma hpos (n : ℕ) : 0 < h n := by unfold h; positivity

private lemma anti : Antitone x := by
  intro n m hnm
  apply sqrt_le_sqrt
  unfold h
  exact one_div_le_one_div_of_le (by positivity)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hnm) pi_pos.le))

private lemma mem (n : ℕ) : x n ∈ Icc (0:ℝ) 1 := by
  refine ⟨sqrt_nonneg _, (anti (Nat.zero_le n)).trans ?_⟩
  have he : h 0 ≤ 1 := by
    unfold h
    apply (div_le_iff₀ (by positivity)).mpr
    norm_num
    linarith [pi_gt_three]
  simpa [x] using sqrt_le_sqrt he

private lemma peak (n : ℕ) : wave (x n) = (-1 : ℝ)^n * h n := by
  rw [wave, x, Real.sq_sqrt (hpos n).le, show 1 / h n = π/2 + n*π by simp [h],
    sin_add_nat_mul_pi, sin_pi_div_two, mul_one, mul_comm]

private lemma height (n : ℕ) :
    1 / ((n : ℝ) + 1) ≤ π * |wave (x n) - wave (x (n+1))| := by
  have eq : wave (x n) - wave (x (n+1)) =
      (-1 : ℝ)^n * (h n + h (n+1)) := by
    rw [peak, peak, pow_succ]
    ring
  rw [eq, abs_mul, abs_neg_one_pow, one_mul, abs_of_pos (add_pos (hpos _) (hpos _))]
  calc
    _ ≤ π * h n := by
      unfold h
      rw [← mul_div_assoc]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith [pi_pos]
    _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (hpos _).le

private lemma drops (v : ℝ → ℝ) (hv : MonotoneOn v (Icc 0 1)) :
    Summable (fun k => v (x k) - v (x (k+1))) := by
  refine summable_of_sum_range_le (c := v (x 0) - v 0)
    (fun k => sub_nonneg.mpr (hv (mem _) (mem _) (anti (Nat.le_succ k)))) ?_
  intro m
  rw [Finset.sum_range_sub' (fun k => v (x k))]
  exact sub_le_sub_left (hv ⟨le_rfl, zero_le_one⟩ (mem m) (mem m).1) _

/-- Finite variation would make the changes at successive peaks summable. -/
lemma unbounded : ¬ BoundedVariationOn wave (Icc (0:ℝ) 1) := by
  intro hv
  obtain ⟨v, w, hv, hw, he⟩ := Arche.Lessons.FourierPointwise.Jordan.split zero_le_one hv
  have hd : Summable (fun k => wave (x k) - wave (x (k+1))) := by
    refine ((drops v hv).sub (drops w hw)).congr ?_
    intro k
    rw [he, he]
    ring
  apply Real.not_summable_one_div_natCast
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun k => by positivity) ?_ (hd.norm.mul_left π)
  intro k
  simpa only [Nat.cast_add, Nat.cast_one, Real.norm_eq_abs] using height k

theorem certificate :
    wave 0 = 0 ∧ HasDerivAt wave 0 0 ∧ Differentiable ℝ wave ∧
      eVariationOn wave (Icc 0 1) = ⊤ := by
  refine ⟨by simp [wave], flat, ?_, by simpa [BoundedVariationOn] using unbounded⟩
  intro y
  by_cases hy : y = 0
  · subst y; exact flat.differentiableAt
  · unfold wave
    fun_prop (disch := positivity)

end Arche.Lessons.Astra.ClaimsDevAnaLebesgueAbsolutelyContinuousClimbWithoutSlope1.Oscillation
