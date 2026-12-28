import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAnaLineariseCriticalEveryDirectionUp1.Sphere
open Metric Filter Topology

theorem uniform {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] [FiniteDimensional ℝ E] (Q : E → ℝ) (c : Continuous Q)
    (hom : ∀ (a : ℝ) x, Q (a • x) = a^2 * Q x) (pos : ∀ x, x ≠ 0 → 0 < Q x) :
    ∃ m : ℝ, 0 < m ∧ (∀ x, m * ‖x‖^2 ≤ Q x) ∧
      ∀ r : E → ℝ, Tendsto (fun x => r x / ‖x‖^2) (𝓝[≠] 0) (𝓝 0) →
        ∃ d > 0, ∀ x : E, ‖x‖ < d → x ≠ 0 → m * ‖x‖^2 / 4 ≤ Q x / 2 + r x := by
  obtain ⟨u,hu,minimal⟩ := (isCompact_sphere (0:E) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) c.continuousOn
  have hm := pos u (by rintro rfl; simp at hu)
  have lower (x : E) : Q u * ‖x‖^2 ≤ Q x := by
    by_cases h : x = 0
    · subst x
      simpa using (hom 0 u).ge
    have hn := norm_pos_iff.mpr h
    have hy : ‖x‖⁻¹ • x ∈ sphere (0:E) 1 := by
      simp [norm_smul,hn.ne']
    have z := mul_le_mul_of_nonneg_left (minimal hy) (sq_nonneg ‖x‖)
    rw [← hom ‖x‖ (‖x‖⁻¹ • x),smul_smul,mul_inv_cancel₀ hn.ne',one_smul,mul_comm] at z
    exact z
  refine ⟨Q u,hm,lower,fun r hr => ?_⟩
  have h := hr.eventually (lt_mem_nhds (show -(Q u/4) < 0 by linarith))
  obtain ⟨d,hd,sub⟩ := Metric.mem_nhdsWithin_iff.mp h
  refine ⟨d,hd,fun x hx ne => ?_⟩
  have a : -(Q u/4) < r x / ‖x‖^2 := sub ⟨by simpa [mem_ball] using hx,ne⟩
  linarith [lower x,(lt_div_iff₀ (pow_pos (norm_pos_iff.mpr ne) 2)).mp a]

end Arche.Lessons.Astra.ClaimsDevAnaLineariseCriticalEveryDirectionUp1.Sphere
