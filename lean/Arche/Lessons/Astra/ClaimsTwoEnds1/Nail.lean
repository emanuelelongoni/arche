import Mathlib

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsTwoEnds1.Nail
noncomputable section

open Set Filter Topology Real

theorem nail (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun ε : ℝ => log (1 + x/ε) / log (1 + 1/ε)) (𝓝[>] 0) (𝓝 1) := by
  have t : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h (a : ℝ) (ha : 0 < a) :
      Tendsto (fun ε : ℝ => log (ε+a) / log ε) (𝓝[>] 0) (𝓝 0) :=
    ((t.add_const a).log (by simpa using ha.ne')).div_atBot tendsto_log_nhdsGT_zero
  have u := ((h x hx.1).sub_const 1).div ((h 1 one_pos).sub_const 1) (by norm_num)
  norm_num at u
  refine u.congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with ε he lt
  change 0 < ε at he
  change ε < 1 at lt
  have hh (a : ℝ) (ha : 0 < a) : log (1 + a/ε) = log (ε+a) - log ε := by
    rw [← log_div (by positivity) he.ne', add_div, div_self he.ne']
  simp only [Pi.div_apply]
  rw [hh x hx.1, hh 1 one_pos, div_sub_one (log_neg he lt).ne, div_sub_one (log_neg he lt).ne,
    div_div_div_cancel_right₀ (log_neg he lt).ne]

end
end Arche.Lessons.Astra.ClaimsTwoEnds1.Nail
