import Mathlib
open Filter Finset Topology Real
namespace Arche.Lessons.Series.Abel
noncomputable section

def partialSum (a : ℕ → ℂ) (n : ℕ) := ∑ k ∈ range n, a k
def weight (a : ℕ → ℂ) (x : ℝ) (n : ℕ) := a n * (x:ℂ)^n

private lemma weighted {a : ℕ → ℂ} {s : ℂ} (ha : Tendsto a atTop (𝓝 s))
    {x : ℝ} (hx : 0 ≤ x) (hu : x < 1) : Summable (weight a x) := by
  obtain ⟨M,hM⟩ := ha.norm.bddAbove_range
  apply Summable.of_norm_bounded ((summable_geometric_of_lt_one hx hu).mul_left M)
  intro n
  simp only [weight, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx]
  exact mul_le_mul_of_nonneg_right (hM (Set.mem_range_self n)) (pow_nonneg hx n)

private lemma identity {a : ℕ → ℂ} {s : ℂ} (h : Tendsto (partialSum a) atTop (𝓝 s))
    {x : ℝ} (hx : 0 ≤ x) (hu : x < 1) :
    Summable (weight a x) ∧
    (∑' n, weight a x n) - s =
      (1-(x:ℂ)) * ∑' n, weight (fun i => partialSum a (i+1)-s) x n := by
  let p := partialSum a
  let b := fun n => p (n+1)
  have hb : Tendsto b atTop (𝓝 s) := (tendsto_add_atTop_iff_nat 1).2 h
  have ha : Tendsto a atTop (𝓝 0) := by
    simpa [b,p,partialSum,sum_range_succ] using hb.sub h
  have hw := weighted ha hx hu
  have hp := weighted h hx hu
  have ht := weighted hb hx hu
  have shift : (∑' n, weight p x n) = (x:ℂ) * ∑' n, weight b x n := by
    rw [hp.tsum_eq_zero_add, show weight p x 0 = 0 by simp [weight,p,partialSum], zero_add,
      ← tsum_mul_left]
    apply tsum_congr
    intro n
    unfold weight b
    rw [pow_succ]
    ring
  have diff : (∑' n, weight a x n) = (1-(x:ℂ)) * ∑' n, weight b x n := by
    rw [sub_mul, one_mul, ← shift, ← ht.tsum_sub hp]
    apply tsum_congr
    intro n
    simp [weight,b,p,partialSum,sum_range_succ,add_mul]
  have hg := hasSum_geometric_of_norm_lt_one (show ‖(x:ℂ)‖ < 1 by simpa [abs_of_nonneg hx])
  have hc := hg.mul_left s
  refine ⟨hw, ?_⟩
  rw [diff, show weight (fun i => partialSum a (i+1)-s) x =
    (fun n => weight b x n - s*(x:ℂ)^n) by funext n; simp [weight,b,p,sub_mul],
    ht.tsum_sub hc.summable, hc.tsum_eq, mul_sub]
  have hn : 1 - (x:ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hu.ne')
  field_simp

private lemma splitBound {b : ℕ → ℂ} (hb : Tendsto b atTop (𝓝 0))
    {ε : ℝ} (_he : 0 < ε) (N : ℕ) (hN : ∀ n ≥ N, ‖b n‖ ≤ ε)
    {x : ℝ} (hx : 0 ≤ x) (hu : x < 1) :
    ‖(1-(x:ℂ)) * ∑' n, weight b x n‖ ≤ (1-x)*(∑ n ∈ range N, ‖b n‖) + ε := by
  have hw := (weighted hb hx hu).norm
  have hg := hasSum_geometric_of_lt_one hx hu
  have e (i : ℕ) : ‖weight b x i‖ = ‖b i‖*x^i := by simp [weight,abs_of_nonneg hx]
  have head : ∑ i ∈ range N, ‖weight b x i‖ ≤ ∑ i ∈ range N, ‖b i‖ := by
    apply sum_le_sum
    intro i _
    rw [e]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hx hu.le)
  have tail : ∑' i, ‖weight b x (i+N)‖ ≤ ε*(1-x)⁻¹ := by
    rw [← hg.tsum_eq, ← tsum_mul_left]
    apply ((summable_nat_add_iff N).2 hw).tsum_le_tsum _ (hg.summable.mul_left ε)
    intro i
    rw [e,pow_add, ← mul_assoc, mul_right_comm]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hx hu.le)).trans
        (hN _ (by omega))) (pow_nonneg hx i)
  have pos := sub_pos.mpr hu
  rw [norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos pos]
  apply le_trans (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hw) pos.le)
  rw [← hw.sum_add_tsum_nat_add N]
  apply (mul_le_mul_of_nonneg_left (add_le_add head tail) pos.le).trans
  rw [mul_add, ← mul_assoc, mul_comm (1-x) ε, mul_assoc, mul_inv_cancel₀ pos.ne', mul_one]

/-- ana.series.abel.proof -/
theorem abel (a : ℕ → ℂ) (s : ℂ) (h : Tendsto (partialSum a) atTop (𝓝 s)) :
    (∀ x : ℝ, 0 ≤ x → x < 1 → Summable (weight a x)) ∧
    Tendsto (fun x => ∑' n, weight a x n) (𝓝[<] (1:ℝ)) (𝓝 s) := by
  refine ⟨fun _ hx hu => (identity h hx hu).1, ?_⟩
  let b := fun i => partialSum a (i+1)-s
  have hb : Tendsto b atTop (𝓝 0) := by
    simpa [b] using ((tendsto_add_atTop_iff_nat 1).2 h).sub_const s
  apply Metric.tendsto_nhds.mpr
  intro δ hd
  have he := half_pos hd
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hb.norm.eventually
    (gt_mem_nhds (show ‖(0:ℂ)‖ < δ/2 by simpa)))
  let C := ∑ i ∈ range N, ‖b i‖
  have hc : Tendsto (fun x : ℝ => (1-x)*C) (𝓝[<] 1) (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub
      (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[<] (1:ℝ) ≤ 𝓝 1))).mul_const C
  filter_upwards [hc.eventually (gt_mem_nhds he), self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (show (0:ℝ)<1 by norm_num))] with x hsmall hu hx
  change x < 1 at hu
  change 0 < x at hx
  rw [dist_eq_norm, (identity h hx.le hu).2]
  exact (splitBound hb he N (fun n hn => (hN n hn).le) hx.le hu).trans_lt
    (by change (1-x)*C + δ/2 < δ; linarith)

end
end Arche.Lessons.Series.Abel
