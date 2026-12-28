import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Tactic

open Filter Topology Set
namespace Arche.Lessons.Astra.ClaimsAnaExchangeUniform2.Wave

theorem certificate (w : ℝ → ℝ) (hw : w 0 ≠ 0) (h : ∀ x : ℝ, 1 ≤ |x| → w x = 0) :
    (∀ s : ℝ, ∀ᶠ n : ℕ in atTop, w (s - n) = 0) ∧
    ¬ TendstoUniformly (fun (n : ℕ) s => w (s - n)) (fun _ => 0) atTop ∧
    ∀ B : Set ℝ, BddAbove B →
      TendstoUniformlyOn (fun (n : ℕ) s => w (s - n)) (fun _ => 0) atTop B := by
  have vanish (s : ℝ) : ∀ᶠ n : ℕ in atTop, ∀ x ≤ s, w (x - n) = 0 := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (s + 1))]
      with n hn x hx
    apply h
    exact le_trans (by linarith : 1 ≤ -(x - (n:ℝ))) (neg_le_abs _)
  refine ⟨fun s => (vanish s).mono fun n hn => hn s le_rfl, ?_, ?_⟩
  · intro hu
    obtain ⟨n, hn⟩ := (Metric.tendstoUniformly_iff.mp hu |w 0| (abs_pos.mpr hw)).exists
    simpa [Real.dist_eq] using hn n
  · rintro B ⟨s, hs⟩
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε he => ?_
    filter_upwards [vanish s] with n hn x hx
    simpa [hn x (hs hx)] using he

end Arche.Lessons.Astra.ClaimsAnaExchangeUniform2.Wave
