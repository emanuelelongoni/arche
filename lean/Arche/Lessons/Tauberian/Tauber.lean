import Mathlib

open Filter Finset Topology
noncomputable section
namespace Arche.Lessons.Tauberian.Tauber

def F (a : ℕ → ℂ) (x : ℝ) := ∑' n, a n * (x:ℂ)^n

lemma headBound (a : ℕ → ℂ) (N : ℕ) {x : ℝ} (hx : 0 ≤ x) (h : x < 1) :
    ‖(∑ n ∈ range (N+1), a n) - ∑ n ∈ range (N+1), a n * (x:ℂ)^n‖ ≤
    (1-x) * ∑ n ∈ range (N+1), (n:ℝ)*‖a n‖ := by
  rw [← sum_sub_distrib, mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro n _
  have p := pow_le_one₀ hx h.le (n := n)
  have b := one_add_mul_le_pow (a := x-1) (by linarith) n
  rw [show 1+(x-1) = x by ring] at b
  rw [← mul_one_sub, norm_mul, ← Complex.ofReal_pow, ← Complex.ofReal_one,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left (show 1-x^n ≤ (1-x)*n by linarith) (norm_nonneg (a n))]

lemma tailBound (a : ℕ → ℂ) {N : ℕ} (hN : 0 < N) {x ε : ℝ}
    (hx : 0 ≤ x) (h : x < 1) (he : 0 < ε)
    (b : ∀ n > N, (n:ℝ)*‖a n‖ ≤ ε) :
    ‖∑' i : ℕ, a (i+(N+1)) * (x:ℂ)^(i+(N+1))‖ ≤ ε/N * (1-x)⁻¹ := by
  have g := (hasSum_geometric_of_lt_one hx h).mul_left (ε/N)
  rw [← g.tsum_eq]
  have maj (i : ℕ) : ‖a (i+(N+1)) * (x:ℂ)^(i+(N+1))‖ ≤ ε/N * x^i := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx]
    apply mul_le_mul _ (pow_le_pow_of_le_one hx h.le (by omega)) (by positivity) (by positivity)
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast show N ≤ i+(N+1) by omega)
      (norm_nonneg _)).trans (b _ (by omega))
  have hs := Summable.of_norm_bounded g.summable maj
  exact (norm_tsum_le_tsum_norm hs.norm).trans (hs.norm.tsum_le_tsum maj g.summable)

/-- ana.tauberian.tauber.proof — comparison at 1 - 1/N. -/
theorem tauber (a : ℕ → ℂ) (s : ℂ)
    (conv : ∀ x : ℝ, 0 ≤ x → x < 1 → Summable (fun n => a n * (x:ℂ)^n))
    (lim : Tendsto (F a) (𝓝[<] 1) (𝓝 s))
    (small : Tendsto (fun n : ℕ => (n:ℂ)*a n) atTop (𝓝 0)) :
    Tendsto (fun N => ∑ n ∈ range (N+1), a n) atTop (𝓝 s) := by
  let x (N : ℕ) : ℝ := 1-1/N
  have hx (N : ℕ) (hN : 0 < N) : 0 ≤ x N ∧ x N < 1 := by
    have H : (1:ℝ) ≤ N := by exact_mod_cast hN
    unfold x
    exact ⟨sub_nonneg.mpr (div_le_self (by norm_num) H), sub_lt_self _ (by positivity)⟩
  have tx : Tendsto x atTop (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa [x] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1
    · filter_upwards [eventually_gt_atTop 0] with N hN using (hx N hN).2
  have u : Tendsto (fun n : ℕ => (n:ℝ)*‖a n‖) atTop (𝓝 0) := by
    simpa [norm_mul] using small.norm
  have mean := ((tendsto_add_atTop_iff_nat 1).mpr u).cesaro
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have e : 0 < ε/3 := by positivity
  obtain ⟨M,hM⟩ := eventually_atTop.1 (u.eventually (gt_mem_nhds e))
  filter_upwards [eventually_ge_atTop M, eventually_gt_atTop 0,
    mean.eventually (gt_mem_nhds e), Metric.tendsto_nhds.1 (lim.comp tx) _ e] with N hM' hN hm hf
  obtain ⟨p,q⟩ := hx N hN
  have H := headBound a N p q
  rw [sum_range_succ' (fun n : ℕ => (n:ℝ)*‖a n‖), Nat.cast_zero, zero_mul, add_zero,
    show 1-x N = (N:ℝ)⁻¹ by simp [x]] at H
  have T := tailBound a hN p q e (fun n hn => (hM n (by omega)).le)
  rw [show 1-x N = (N:ℝ)⁻¹ by simp [x], inv_inv, div_mul_cancel₀ _ (by positivity)] at T
  apply lt_of_le_of_lt (dist_triangle _ (F a (x N)) _)
  change dist (F a (x N)) s < ε/3 at hf
  rw [dist_eq_norm, F, ← (conv _ p q).sum_add_tsum_nat_add (N+1), ← sub_sub]
  apply lt_of_le_of_lt (add_le_add_left (norm_sub_le _ _) _)
  unfold F at hf
  rw [← (conv _ p q).sum_add_tsum_nat_add (N+1)] at hf
  linarith [H.trans_lt hm]

end Arche.Lessons.Tauberian.Tauber
