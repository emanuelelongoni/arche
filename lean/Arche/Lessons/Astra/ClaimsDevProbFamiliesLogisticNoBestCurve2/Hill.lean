import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevProbFamiliesLogisticNoBestCurve2.Hill
open Filter Real
open scoped Topology
noncomputable section

def term (x : ℝ) := -log (1 + exp (-x))

variable {n d : ℕ}

def L (z : Fin n → Fin d → ℝ) (β : Fin d → ℝ) :=
  -∑ i, log (1 + exp (-(z i ⬝ᵥ β)))

private lemma bound (z : Fin n → Fin d → ℝ) (β : Fin d → ℝ) (j : Fin n) (t : ℝ) :
    L z (t • β) ≤ term (z j ⬝ᵥ (t • β)) ∧
    term (z j ⬝ᵥ (t • β)) ≤ (z j ⬝ᵥ β) * t := by
  constructor
  · unfold L term
    apply neg_le_neg
    exact Finset.single_le_sum (f := fun i => log (1 + exp (-(z i ⬝ᵥ (t • β)))))
      (fun i _ => log_nonneg (le_add_of_nonneg_right (exp_pos _).le)) (Finset.mem_univ j)
  · rw [term, dotProduct_smul, smul_eq_mul, mul_comm t]
    have h := log_le_log (exp_pos (-((z j ⬝ᵥ β) * t)))
      (le_add_of_nonneg_left (show (0 : ℝ) ≤ 1 by norm_num))
    rw [log_exp] at h
    linarith

theorem direction_of_the_hill (z : Fin n → Fin d → ℝ) (β : Fin d → ℝ) :
    (∀ j, z j ⬝ᵥ β < 0 → Tendsto (fun t : ℝ => L z (t • β)) atTop atBot) ∧
    (∀ i j k, z i ⬝ᵥ β = 5 → z j ⬝ᵥ β = 0 → z k ⬝ᵥ β = -1/100 →
      Tendsto (fun t : ℝ => term (z i ⬝ᵥ (t • β))) atTop (𝓝 0) ∧
      (∀ t : ℝ, term (z j ⬝ᵥ (t • β)) = -log 2) ∧
      (∀ t : ℝ, L z (t • β) ≤ term (z k ⬝ᵥ (t • β)) ∧ term (z k ⬝ᵥ (t • β)) ≤ -t/100) ∧
      Tendsto (fun t : ℝ => L z (t • β)) atTop atBot) := by
  have falls (j : Fin n) (h : z j ⬝ᵥ β < 0) :
      Tendsto (fun t : ℝ => L z (t • β)) atTop atBot :=
    tendsto_atBot_mono (fun t => (bound z β j t).1.trans (bound z β j t).2)
      (tendsto_id.const_mul_atTop_of_neg h)
  refine ⟨falls, fun i j k hi hj hk => ⟨?_, ?_, ?_, falls k (by rw [hk]; norm_num)⟩⟩
  · have h : Tendsto (fun t : ℝ => exp (-(t * 5))) atTop (𝓝 0) := by
      simp_rw [← mul_neg, mul_comm _ (-5 : ℝ)]
      exact tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
    simpa [term, dotProduct_smul, hi, smul_eq_mul] using
      ((h.const_add 1).log (by norm_num)).neg
  · intro t
    norm_num [term, dotProduct_smul, hj]
  · intro t
    have h := bound z β k t
    rw [hk, show (-1 : ℝ) / 100 * t = -t / 100 by ring] at h
    exact h

end
end Arche.Lessons.Astra.ClaimsDevProbFamiliesLogisticNoBestCurve2.Hill
