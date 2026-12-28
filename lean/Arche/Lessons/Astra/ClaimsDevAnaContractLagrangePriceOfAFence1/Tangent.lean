import Mathlib

open Set Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevAnaContractLagrangePriceOfAFence1.Tangent

theorem certificate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {a : E} {D : E →L[ℝ] ℝ} (hf : ConvexOn ℝ univ f)
    (d : HasFDerivAt f D a) (x : E) : f a + D (x-a) ≤ f x := by
  apply add_le_of_le_sub_left
  apply le_of_tendsto (d.hasLineDerivAt (x-a)).tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with t ht hu
  change 0 < t at ht
  have h := hf.2 (mem_univ a) (mem_univ x) (sub_nonneg.mpr (le_of_lt hu))
    ht.le (sub_add_cancel 1 t)
  rw [show (1-t) • a + t • x = a + t • (x-a) by module] at h
  simp only [smul_eq_mul] at h ⊢
  rw [inv_mul_le_iff₀ ht]
  linarith

end Arche.Lessons.Astra.ClaimsDevAnaContractLagrangePriceOfAFence1.Tangent
