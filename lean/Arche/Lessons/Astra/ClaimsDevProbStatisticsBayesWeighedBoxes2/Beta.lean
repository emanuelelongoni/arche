import Arche.Lessons.GammaFunction.Beta

namespace Arche.Lessons.Astra.ClaimsDevProbStatisticsBayesWeighedBoxes2.Beta

open Set MeasureTheory Arche.Lessons.GammaFunction.Beta
noncomputable section

/-- Uniform prior on (0,1), updated by k heads and n-k tails. -/
def mean (k n : ℕ) : ℝ :=
  (∫ t in Ioo (0 : ℝ) 1, t * (t ^ k * (1 - t) ^ (n - k))) /
    (∫ t in Ioo (0 : ℝ) 1, t ^ k * (1 - t) ^ (n - k))

private lemma mass (k l : ℕ) :
    (∫ t in Ioo (0 : ℝ) 1, t ^ k * (1 - t) ^ l) = B (l + 1) (k + 1) := by
  unfold B W
  simp only [add_sub_cancel_right, Real.rpow_natCast]
  exact setIntegral_congr_fun measurableSet_Ioo fun _ _ => mul_comm _ _

lemma formula (k n : ℕ) (h : k ≤ n) : mean k n = (k + 1 : ℝ) / (n + 2 : ℝ) := by
  have hk : 0 < (k : ℝ) + 1 := by positivity
  have hl : 0 < ((n - k : ℕ) : ℝ) + 1 := by positivity
  have shift (t : ℝ) : t * (t ^ k * (1 - t) ^ (n - k)) =
      t ^ (k + 1) * (1 - t) ^ (n - k) := by ring
  unfold mean
  simp_rw [shift]
  rw [mass, mass, Nat.cast_add, Nat.cast_one, step hk hl,
      mul_div_cancel_right₀ _ (positive hk hl).ne', Nat.cast_sub h]
  ring

theorem beta_mean :
    (∀ k n : ℕ, k ≤ n → mean k n = (k + 1 : ℝ) / (n + 2 : ℝ)) ∧
    mean 3 3 = 4/5 ∧ mean (3 + 4) (3 + 5) = 4/5 ∧ mean 1 1 = 2/3 := by
  refine ⟨formula, ?_⟩
  rw [formula 3 3 (by decide), formula (3 + 4) (3 + 5) (by decide), formula 1 1 (by decide)]
  norm_num

end
end Arche.Lessons.Astra.ClaimsDevProbStatisticsBayesWeighedBoxes2.Beta
