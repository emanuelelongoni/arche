import Mathlib
namespace Arche.Lessons.Astra.ClaimsNearest1.Sum
open MeasureTheory Set Real Filter Topology
noncomputable section

theorem certificate (a : ℕ → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ i, a i < 1) :
    Tendsto (fun n => ∏ i ∈ Finset.range n, (1 - a i)) atTop (𝓝 0) ↔ ¬ Summable a := by
  have pos (i : ℕ) : 0 < 1 - a i := sub_pos.mpr (hb i)
  constructor
  · intro hz h
    have hs : Summable (fun i => log (1 - a i)) := by
      simpa only [sub_eq_add_neg] using Real.summable_log_one_add_of_summable h.neg
    have he := (Real.hasProd_of_hasSum_log pos hs.hasSum).tendsto_prod_nat
    exact (exp_pos _).ne (tendsto_nhds_unique hz he)
  · intro h
    have hdiv := (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun i => (ha i).le)).mp h
    refine squeeze_zero (fun n => Finset.prod_nonneg fun i _ => (pos i).le)
      (fun n => ?_) (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hdiv))
    change _ ≤ exp (-(∑ i ∈ Finset.range n, a i))
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun i _ => (pos i).le) fun i _ => by linarith [add_one_le_exp (-a i)]

end
end Arche.Lessons.Astra.ClaimsNearest1.Sum
