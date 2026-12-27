import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevAnaSpreadSegmentShadowOfACircle1.Needle
open Real InnerProductSpace
noncomputable section
def u (k : ℝ) (x : ℂ) := log (1/‖x‖) / log (1/k)
theorem certificate :
    (∀ k : ℝ, 0 < k → k < 1 →
      (∀ x : ℂ, x ≠ 0 → HarmonicAt (u k) x) ∧
      (∀ x : ℂ, ‖x‖ = 1 → u k x = 0) ∧ (∀ x : ℂ, ‖x‖ = k → u k x = 1)) ∧
    ∀ x : ℂ, ‖x‖ = 1/10 → u ((10:ℝ)⁻¹^6) x = 1/6 := by
  constructor
  · intro k hk hk'
    refine ⟨?_,fun x hx => by simp [u,hx],?_⟩
    · intro x hx
      have h := (show AnalyticAt ℂ (fun z => z) x by fun_prop).harmonicAt_log_norm hx
      rw [show u k = (log (1/k))⁻¹ • (-(fun x : ℂ => log ‖x‖)) by
        funext z; simp [u,div_eq_mul_inv,mul_comm]]
      exact h.neg.const_smul
    · intro x hx
      rw [u,hx,div_self (log_pos ((one_lt_div hk).mpr hk')).ne']
  intro x hx
  have p : 0 < log 10 := log_pos (by norm_num)
  rw [u,hx,one_div,one_div,inv_inv,one_div,inv_pow,inv_inv,log_pow]
  norm_num
  field_simp
end
end Arche.Lessons.Astra.ClaimsDevAnaSpreadSegmentShadowOfACircle1.Needle
