import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaExchangeDerivativeStairsAndDiagonal1.Waves

open Filter Topology

noncomputable def f (p q : ℝ) (n : ℕ) (x : ℝ) :=
  Real.sin ((n : ℝ) ^ q * x) / (n : ℝ) ^ p

private lemma uniform {a : ℝ} (ha : a < 0) {g : ℕ → ℝ → ℝ}
    (h : ∀ n : ℕ, 0 < n → ∀ x, |g n x| ≤ (n : ℝ) ^ a) :
    TendstoUniformly g (fun _ => 0) atTop := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ a) atTop (𝓝 0) := by
    simpa only [neg_neg, Function.comp_def] using
      (tendsto_rpow_neg_atTop (neg_pos.mpr ha)).comp tendsto_natCast_atTop_atTop
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [eventually_gt_atTop 0, ht.eventually (gt_mem_nhds hε)] with n hn he x
  rw [Real.dist_eq, zero_sub, abs_neg]
  exact (h n hn x).trans_lt he

theorem certificate (p q : ℝ) (hp : 0 < p) (_hq : 0 ≤ q) :
    TendstoUniformly (f p q) (fun _ => 0) atTop ∧
    (∀ n : ℕ, 0 < n → ∀ x, HasDerivAt (f p q n)
      (Real.cos ((n : ℝ) ^ q * x) * (n : ℝ) ^ (q - p)) x) ∧
    (∀ n : ℕ, 0 < n → deriv (f p q n) 0 = (n : ℝ) ^ (q - p) ∧
      ∀ x, |deriv (f p q n) x| ≤ (n : ℝ) ^ (q - p)) ∧
    (q < p → TendstoUniformly (fun n => deriv (f p q n)) (fun _ => 0) atTop) ∧
    (p ≤ q → ¬ Tendsto (fun n => deriv (f p q n) 0) atTop (𝓝 0)) := by
  have hd (n : ℕ) (hn : 0 < n) (x : ℝ) : HasDerivAt (f p q n)
      (Real.cos ((n : ℝ) ^ q * x) * (n : ℝ) ^ (q - p)) x := by
    rw [Real.rpow_sub (by positivity : 0 < (n : ℝ)), ← mul_div_assoc]
    simpa only [id_eq, mul_one] using!
      (((hasDerivAt_id' x).const_mul ((n : ℝ) ^ q)).sin.div_const ((n : ℝ) ^ p))
  have hz (n : ℕ) (hn : 0 < n) : deriv (f p q n) 0 = (n : ℝ) ^ (q - p) := by
    simpa using (hd n hn 0).deriv
  have hb (n : ℕ) (hn : 0 < n) (x : ℝ) : |deriv (f p q n) x| ≤ (n : ℝ) ^ (q - p) := by
    rw [(hd n hn x).deriv, abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
    exact mul_le_of_le_one_left (by positivity) (Real.abs_cos_le_one _)
  refine ⟨?_, hd, fun n hn => ⟨hz n hn, hb n hn⟩, fun h => uniform (sub_neg.mpr h) hb, ?_⟩
  · apply uniform (neg_neg_of_pos hp)
    intro n hn x
    rw [f, abs_div, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _),
      Real.rpow_neg (Nat.cast_nonneg n), ← one_div]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
  · intro h hlim
    have h1 : (1 : ℝ) ≤ 0 := by
      apply ge_of_tendsto hlim
      filter_upwards [eventually_gt_atTop 0] with n hn
      rw [hz n hn]
      exact Real.one_le_rpow (by exact_mod_cast hn) (sub_nonneg.mpr h)
    exact one_pos.not_ge h1

end Arche.Lessons.Astra.ClaimsDevAnaExchangeDerivativeStairsAndDiagonal1.Waves
