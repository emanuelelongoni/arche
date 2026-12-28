import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

open MeasureTheory Set
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaMeasureRadonNikodymWhichCoin2.Best

def f (x : ℝ) := 2*x-2
def σ (A : Set ℝ) := ∫ x in A, f x
lemma value (a b : ℝ) (h : a ≤ b) : σ (Icc a b) = b^2-2*b-(a^2-2*a) := by
  rw [σ,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le h]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => x^2-2*x) ?_
    ((show Continuous f by unfold f; fun_prop).intervalIntegrable a b)
  intro x _
  simpa [f] using! (hasDerivAt_pow 2 x).sub ((hasDerivAt_id' x).const_mul 2)

lemma integ {A : Set ℝ} (m : MeasurableSet A) (h : A ⊆ Icc 0 3) :
    Integrable (A.indicator f) volume :=
  (((show Continuous f by unfold f; fun_prop).integrableOn_Icc).mono_set h).integrable_indicator m

theorem best_set :
    (∀ A : Set ℝ, MeasurableSet A → A ⊆ Icc 0 3 → -1 ≤ σ A ∧ σ A ≤ 4) ∧
    σ (Icc 1 3) = 4 ∧ σ (Icc 0 1) = -1 ∧ σ (Icc 0 3) = 3 := by
  have hi : σ (Icc 1 3) = 4 := by rw [value _ _ (by norm_num)]; norm_num
  have lo : σ (Icc 0 1) = -1 := by rw [value _ _ (by norm_num)]; norm_num
  refine ⟨?_,hi,lo,by rw [value _ _ (by norm_num)]; norm_num⟩
  intro A m h
  rw [← hi,← lo,σ,σ,σ,← integral_indicator m,← integral_indicator measurableSet_Icc,
    ← integral_indicator measurableSet_Icc]
  constructor
  · refine integral_mono (integ measurableSet_Icc (Icc_subset_Icc le_rfl (by norm_num))) (integ m h) ?_
    intro x
    simp only [indicator,f,mem_Icc]
    split_ifs <;> grind
  · refine integral_mono (integ m h) (integ measurableSet_Icc (Icc_subset_Icc (by norm_num) le_rfl)) ?_
    intro x
    simp only [indicator,f,mem_Icc]
    split_ifs <;> grind

end Arche.Lessons.Astra.ClaimsDevAnaMeasureRadonNikodymWhichCoin2.Best
