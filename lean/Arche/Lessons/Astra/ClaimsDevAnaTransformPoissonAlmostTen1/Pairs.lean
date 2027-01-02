import Arche.Lessons.GammaFunction.Theta

namespace Arche.Lessons.Astra.ClaimsDevAnaTransformPoissonAlmostTen1.Pairs

open Arche.Lessons.GammaFunction.Theta
open Real Set Filter
open scoped Topology
noncomputable section

def pairs (m : ℕ) : Set (ℤ × ℤ) := {v | v.1^2 + v.2^2 = (m : ℤ)}
def r (m : ℕ) := Nat.card (pairs m)
def weight (t : ℝ) (m : ℕ) := exp (-π * m * t)

lemma finite (m : ℕ) : (pairs m).Finite := by
  have bound (a b : ℤ) (h : a^2 + b^2 = (m : ℤ)) : a ∈ Icc (-(m : ℤ)) m := by
    constructor <;> nlinarith [sq_nonneg b]
  refine ((finite_Icc (-(m : ℤ)) (m : ℤ)).prod (finite_Icc (-(m : ℤ)) (m : ℤ))).subset ?_
  exact fun v h => ⟨bound _ _ h, bound _ _ ((add_comm _ _).trans h)⟩

lemma gaussian {t : ℝ} (ht : 0 < t) : Summable (fun n : ℤ => g t n) :=
  Complex.summable_ofReal.mp (summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
    ((decay ht).comp_tendsto Int.tendsto_coe_cofinite))

lemma group_pairs {t : ℝ} (ht : 0 < t) :
    HasSum (fun m => (r m : ℝ) * weight t m) (theta t ^ 2) := by
  let N := fun v : ℤ × ℤ => (v.1^2 + v.2^2).toNat
  have h := (gaussian ht).norm
  have pairsum := (h.mul_norm h).of_norm.hasSum.tsum_fiberwise N
  rw [sq, theta, tsum_mul_tsum_of_summable_norm h h]
  refine pairsum.congr_fun fun m => ?_
  have fiber : N ⁻¹' {m} = pairs m := by
    ext v
    change (v.1^2 + v.2^2).toNat = m ↔ v.1^2 + v.2^2 = (m : ℤ)
    have := sq_nonneg v.1
    have := sq_nonneg v.2
    omega
  have each (v : N ⁻¹' {m}) : g t v.val.1 * g t v.val.2 = weight t m := by
    have e : v.val.1^2 + v.val.2^2 = (m : ℤ) :=
      (show v.val ∈ pairs m by rw [← fiber]; exact v.property)
    have eq : (v.val.1 : ℝ)^2 + (v.val.2 : ℝ)^2 = m := by exact_mod_cast e
    unfold g weight
    rw [← exp_add, ← eq]
    ring_nf
  rw [tsum_congr each, tsum_const, nsmul_eq_mul, fiber, r]

/-- Only the origin survives on the transformed side of Poisson summation. -/
lemma theta_limit : Tendsto theta atTop (𝓝 1) := by
  let L : ℤ → ℝ := fun n => if n = 0 then 1 else 0
  have limit (n : ℤ) : Tendsto (fun t => g t n) atTop (𝓝 (L n)) := by
    by_cases hn : n = 0
    · simp [hn, g, L]
    have hn' : 0 < (n : ℝ)^2 := sq_pos_of_ne_zero (by exact_mod_cast hn)
    have h := tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_id.const_mul_atTop pi_pos).atTop_mul_const hn')
    simpa [g, L, hn, Function.comp_def] using h
  have total : ∑' n : ℤ, L n = 1 := by simp [L]
  rw [← total]
  refine tendsto_tsum_of_dominated_convergence (gaussian one_pos) limit ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht n
  rw [Real.norm_eq_abs, g, abs_of_pos (exp_pos _), g, exp_le_exp]
  exact mul_le_mul_of_nonneg_right (by nlinarith [pi_pos]) (sq_nonneg _)

lemma scaled : Tendsto (fun t => t * theta t ^ 2) (𝓝[>] 0) (𝓝 1) := by
  have h := (theta_limit.comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))).pow 2
  rw [one_pow] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simp only [Function.comp_apply]
  rw [inversion ht, mul_pow, div_pow, sq_sqrt ht.le, one_div, one_pow]
  field_simp

lemma weights {t : ℝ} (ht : 0 < t) :
    HasSum (weight t) (1 / (1 - exp (-π * t))) := by
  have h := hasSum_geometric_of_lt_one (exp_pos (-π*t)).le
    (exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr pi_pos) ht))
  rw [one_div]
  refine h.congr_fun fun m => ?_
  rw [weight, ← exp_natCast_mul]
  congr 1
  ring

lemma ratio_limit : Tendsto (fun t => (1 - exp (-π*t)) / t) (𝓝[>] 0) (𝓝 π) := by
  have d : HasDerivAt (fun t => 1 - exp (-π*t)) π 0 := by
    simpa using ((((hasDerivAt_id' (0 : ℝ)).const_mul (-π)).exp).const_sub 1)
  have lim := (hasDerivAt_iff_tendsto_slope_zero.mp d).mono_left
    (show 𝓝[>] (0:ℝ) ≤ 𝓝[≠] 0 from nhdsWithin_mono _ fun _ h => ne_of_gt h)
  simpa [smul_eq_mul, div_eq_mul_inv, mul_comm] using lim

theorem certificate :
    (∀ m : ℕ, (pairs m).Finite) ∧
    (∀ t : ℝ, 0 < t → HasSum (fun m => (r m : ℝ) * weight t m) (theta t ^ 2) ∧
      HasSum (weight t) (1 / (1 - exp (-π * t)))) ∧
    Tendsto (fun t => t * theta t ^ 2) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun t => (∑' m, (r m : ℝ) * weight t m) / (∑' m, weight t m))
      (𝓝[>] 0) (𝓝 π) := by
  refine ⟨finite, fun _ ht => ⟨group_pairs ht, weights ht⟩, scaled, ?_⟩
  have h := ratio_limit.mul scaled
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [(group_pairs ht).tsum_eq, (weights ht).tsum_eq, one_div, div_inv_eq_mul]
  field_simp

end
end Arche.Lessons.Astra.ClaimsDevAnaTransformPoissonAlmostTen1.Pairs
