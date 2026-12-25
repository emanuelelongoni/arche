import Arche.Lessons.First.W5Exchange.Corner
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option autoImplicit false

open Set Filter Topology MeasureTheory

namespace Arche.Developments.StairsAndDiagonal.Claim2

/-!
Certificate for the claim `m2` of `dev.ana.exchange.derivative.stairs-and-diagonal`: areas pass to
a uniform limit, slopes do not. The curves are those of `ana.exchange.eg-corner`.
-/

open Arche.Lessons.First.W5Exchange

/-- If two integrable functions differ on `[a, b]` nowhere by more than `r`, their integrals differ
by at most `r (b - a)`. -/
theorem areas {a b r : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume a b)
    (hg : IntervalIntegrable g volume a b) (h : ∀ x ∈ Icc a b, |f x - g x| ≤ r) :
    |(∫ x in a..b, f x) - ∫ x in a..b, g x| ≤ r * (b - a) := by
  rw [← intervalIntegral.integral_sub hf hg, ← Real.norm_eq_abs,
    ← abs_of_nonneg (sub_nonneg.2 hab)]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
  rw [uIoc_of_le hab] at hx
  exact h x (Ioc_subset_Icc_self hx)

/-- The claim `m2`. -/
theorem certificate :
    -- the bound for the areas
    (∀ (a b r : ℝ) (f g : ℝ → ℝ), a ≤ b → IntervalIntegrable f volume a b →
      IntervalIntegrable g volume a b → (∀ x ∈ Icc a b, |f x - g x| ≤ r) →
      |(∫ x in a..b, f x) - ∫ x in a..b, g x| ≤ r * (b - a)) ∧
    -- so the areas under continuous functions pass to a uniform limit
    (∀ (a b : ℝ) (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ), a ≤ b → (∀ n, ContinuousOn (f n) (Icc a b)) →
      TendstoUniformlyOn f g atTop (Icc a b) →
      Tendsto (fun n => ∫ x in a..b, f n x) atTop (𝓝 (∫ x in a..b, g x))) ∧
    -- the curves lie between `|x|` and `|x| + 1/n`, and the error at `0` is `1/n`
    (∀ n : ℕ, 1 ≤ n → (∀ x : ℝ, |x| ≤ √(x ^ 2 + 1 / (n : ℝ) ^ 2) ∧
      √(x ^ 2 + 1 / (n : ℝ) ^ 2) ≤ |x| + 1 / n) ∧ √((0 : ℝ) ^ 2 + 1 / (n : ℝ) ^ 2) = 1 / n) ∧
    -- they converge uniformly to `|x|`
    TendstoUniformly (fun (n : ℕ) (x : ℝ) => √(x ^ 2 + 1 / (n : ℝ) ^ 2)) (fun x => |x|) atTop ∧
    -- they have the slope `0` at `0`
    (∀ n : ℕ, 1 ≤ n → HasDerivAt (fun x : ℝ => √(x ^ 2 + 1 / (n : ℝ) ^ 2)) 0 0) ∧
    -- `|x|` has no slope at `0`
    ¬ ∃ s, HasDerivAt (fun x : ℝ => |x|) s 0 := by
  refine ⟨fun a b r f g hab hf hg h => areas hab hf hg h, fun a b f g hab hf h => ?_,
    fun n _ => ⟨Corner.bounds n, ?_⟩, Corner.uniform, fun n hn => ?_,
    fun ⟨_, hs⟩ => not_differentiableAt_abs_zero hs.differentiableAt⟩
  · have hg : ContinuousOn g (Icc a b) := h.continuousOn (Frequently.of_forall hf)
    have int {k : ℝ → ℝ} (hk : ContinuousOn k (Icc a b)) : IntervalIntegrable k volume a b :=
      ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hab])
    rw [Metric.tendsto_nhds]
    intro ε hε
    have pos : 0 < b - a + 1 := by linarith
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 h (ε / (b - a + 1)) (by positivity)] with n hn
    have key := areas hab (int (hf n)) (int hg) (r := ε / (b - a + 1)) fun x hx => by
      rw [← Real.dist_eq, dist_comm]; exact (hn x hx).le
    rw [Real.dist_eq]
    refine key.trans_lt ?_
    rw [div_mul_eq_mul_div, div_lt_iff₀ pos]
    nlinarith
  · rw [zero_pow two_ne_zero, zero_add, ← one_div_pow, Real.sqrt_sq (by positivity)]
  · have d := Corner.hasDerivAt hn 0
    rwa [Corner.slope, zero_div] at d

end Arche.Developments.StairsAndDiagonal.Claim2
