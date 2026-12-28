import Arche.Lessons.FourierPointwise.Lacunary

open Arche.Lessons.FourierPointwise.Shared Arche.Lessons.FourierPointwise.Lacunary
namespace Arche.Lessons.Astra.ClaimsDevAnaFourierLacunaryWeighingWithPowersOfThree2.Exists

/-- Index the proposed nonzero coefficients starting with the frequency 5. -/
theorem certificate :
    Summable (fun k : ℕ => (1 / ((k+1 : ℕ) : ℝ)) ^ 2) ∧
    ¬ ∃ f : ℝ → ℂ, Continuous f ∧ Function.Periodic f 1 ∧
      (∀ k : ℕ, coeff f (5^(k+1)) = 1 / ((k+1 : ℕ) : ℂ)) ∧
      (∀ n : ℤ, (∀ k : ℕ, n ≠ 5^(k+1)) → coeff f n = 0) := by
  constructor
  · simp only [div_pow, one_pow]
    exact (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
  rintro ⟨f,hf,hp,hk,h0⟩
  let lam : ℕ → ℤ := fun k => 5^(k+1)
  have pos (k : ℕ) : 1 ≤ lam k := one_le_pow₀ (by norm_num)
  have gaps (k : ℕ) : (5:ℝ) * lam k ≤ lam (k+1) := by
    unfold lam
    rw [pow_succ 5 (k+1), mul_comm]
    push_cast
    exact le_rfl
  obtain ⟨_, bound⟩ := lacunary (by norm_num : (1:ℝ) < 5)
  obtain ⟨_, _, hs, _⟩ := (bound lam pos gaps f hf hp h0).1
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff 1).mp
  simpa only [lam, hk, norm_div, norm_one, Complex.norm_natCast] using hs

end Arche.Lessons.Astra.ClaimsDevAnaFourierLacunaryWeighingWithPowersOfThree2.Exists
