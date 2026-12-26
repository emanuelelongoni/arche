import Arche.Lessons.Astra.ClaimsDevAnaStepsMemoryMinusFive2.Shared

namespace Arche.Lessons.Astra.ClaimsDevAnaStepsMemoryMinusFive2.Counter

open Shared Filter Topology

lemma start (d : ℕ → ℕ → ℝ) (h : ∀ k, Tendsto (fun n => d n k) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ k : ℕ, k ≤ 1 → ‖d n k‖ < ε := by
  intro ε he
  filter_upwards [Metric.tendsto_nhds.mp (h 0) ε he,Metric.tendsto_nhds.mp (h 1) ε he]
    with n hn hm k hk
  interval_cases k
  · simpa using hn
  · simpa using hm

theorem bad : ¬ Converges 1 0 2 0 ∧ ¬ Converges 3 (-2) 0 (-1) := by
  constructor
  · intro hc
    let z := fun n k : ℕ => 2 * (k:ℝ) / n
    have result := hc ℝ 1 0 one_pos le_rfl (fun _ _ => 1) (fun t => t)
      continuousOn_const (by intros; simp)
      (fun t _ => (hasDerivAt_id' t).hasDerivWithinAt) z
      (by intros; simp [z]; ring)
      (start (fun n k => z n k - k*(1/(n:ℝ))) (by
        intro k
        simpa [z,div_eq_mul_inv] using
          ((tendsto_const_nhds (x := 2 * (k:ℝ))).mul
            (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop).sub
            ((tendsto_const_nhds (x := (k:ℝ))).mul
              (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop)))
      1 one_pos
    obtain ⟨n,hn,ne⟩ := (result.and (eventually_gt_atTop 0)).exists
    have r := hn n le_rfl
    have np : (n:ℝ) ≠ 0 := by positivity
    have zn : z n n = 2 := by unfold z; field_simp
    simp [zn,← mul_div_assoc,np] at r
  · intro hc
    let z := fun n k : ℕ => (2:ℝ)^k / 2^n
    have result := hc ℝ 1 0 one_pos le_rfl (fun _ _ => 0) (fun _ => 0)
      continuousOn_const (by intros; simp)
      (fun t _ => (hasDerivAt_const t (0:ℝ)).hasDerivWithinAt) z
      (by intros; simp [z]; ring)
      (start (fun n k => z n k - 0) (by
        intro k
        simp only [sub_zero,z]
        exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))))
      1 one_pos
    obtain ⟨n,hn⟩ := result.exists
    have r := hn n le_rfl
    simp [z] at r

end Arche.Lessons.Astra.ClaimsDevAnaStepsMemoryMinusFive2.Counter
