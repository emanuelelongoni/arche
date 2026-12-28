import Mathlib
open Filter Finset
open scoped Topology
namespace Arche.Lessons.Astra.ClaimsStatistics1.Telephone
def Vanish (c : ℕ → ℝ) : Prop :=
  ∀ x : ℝ, 0 < x → Tendsto (fun n => ∑ i ∈ range n, c i * x^i) atTop (𝓝 0)

lemma shift {c : ℕ → ℝ} (hc : Vanish c) (x : ℝ) (hx : 0 < x) :
    Tendsto (fun n => (∑ i ∈ range n, c (i+1) * x^i) * x) atTop (𝓝 (-c 0)) := by
  have h := ((hc x hx).comp (tendsto_add_atTop_nat 1)).sub_const (c 0)
  simpa [Function.comp_def, sum_range_succ', sum_mul, pow_succ, mul_assoc] using h

lemma first {c : ℕ → ℝ} (hc : Vanish c) : c 0 = 0 := by
  have ht := ((hc 1 one_pos).comp (tendsto_add_atTop_nat 1)).sub (hc 1 one_pos)
  have hz : Tendsto c atTop (𝓝 0) := by
    simpa [Function.comp_def, sum_range_succ] using ht
  obtain ⟨C,hC⟩ := hz.isBoundedUnder_le_abs.eventually_le
  sorry
#check Filter.Tendsto.isBoundedUnder_le
#check Filter.Tendsto.bddAbove_range
#check le_of_tendsto
#check tendsto_add_atTop_nat
#check NormedSpace.expSeries_div_hasSum_exp

