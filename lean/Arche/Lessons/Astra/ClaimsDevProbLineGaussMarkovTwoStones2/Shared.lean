import Mathlib
open MeasureTheory ProbabilityTheory
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevProbLineGaussMarkovTwoStones2.Shared

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {v : ℝ} {Y : ι → Ω → ℝ}

/-- The observations may have arbitrary means. Centering leaves every covariance unchanged. -/
structure Model (P : Measure Ω) (v : ℝ) (Y : ι → Ω → ℝ) : Prop where
  pos : 0 < v
  second : ∀ i, MemLp (Y i) 2 P
  variance : ∀ i, Var[Y i; P] = v
  uncorr : ∀ i j, i ≠ j → cov[Y i,Y j; P] = 0

def estimate (Y : ι → Ω → ℝ) (a : ι → ℝ) : Ω → ℝ :=
  ∑ i, fun ω => a i * Y i ω

lemma Model.cov (H : Model P v Y) (a b : ι → ℝ) :
    cov[estimate Y a, estimate Y b; P] = (∑ i, a i * b i) * v := by
  classical
  unfold estimate
  rw [covariance_sum_sum (fun i => (H.second i).const_mul (a i))
    (fun j => (H.second j).const_mul (b j)), Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · rw [covariance_const_mul_left,covariance_const_mul_right,covariance_self (H.second i).aemeasurable,H.variance]
    ring
  · intro j _ hj
    rw [covariance_const_mul_left,covariance_const_mul_right,H.uncorr i j (Ne.symm hj)]
    ring
  · simp

lemma Model.var (H : Model P v Y) (a : ι → ℝ) :
    Var[estimate Y a; P] = (∑ i, a i ^ 2) * v := by
  have he : Integrable (estimate Y a) P := by
    unfold estimate
    exact integrable_finsetSum' _ fun i _ => ((H.second i).integrable one_le_two).const_mul _
  simpa only [covariance_self he.aemeasurable, sq] using H.cov a a

lemma Model.mean (H : Model P v Y) (a : ι → ℝ) :
    P[estimate Y a] = ∑ i, a i * P[Y i] := by
  unfold estimate
  simp only [Finset.sum_apply]
  rw [integral_finsetSum _ (fun i _ => ((H.second i).integrable one_le_two).const_mul (a i))]
  simp only [integral_const_mul]

end Arche.Lessons.Astra.ClaimsDevProbLineGaussMarkovTwoStones2.Shared
