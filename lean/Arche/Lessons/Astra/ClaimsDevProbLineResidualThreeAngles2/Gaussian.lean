import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Tactic

namespace Arche.Lessons.Astra.ClaimsDevProbLineResidualThreeAngles2.Gaussian

open MeasureTheory ProbabilityTheory

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

def average (Y : Fin 3 → Ω → ℝ) : Ω → ℝ :=
  (1 / 3 : ℝ) • (Y 0 + Y 1 + Y 2)

def spread (Y : Fin 3 → Ω → ℝ) (ω : Ω) : ℝ :=
  max (max (Y 0 ω) (Y 1 ω)) (Y 2 ω) - min (min (Y 0 ω) (Y 1 ω)) (Y 2 ω)

abbrev Pair := Fin 3 × Fin 3

def differences (Y : Fin 3 → Ω → ℝ) (ω : Ω) (ij : Pair) : ℝ :=
  Y ij.1 ω - Y ij.2 ω

private def width (d : Pair → ℝ) : ℝ :=
  max (max (d (0,0)) (d (1,0))) (d (2,0)) - min (min (d (0,0)) (d (1,0))) (d (2,0))

omit [IsProbabilityMeasure P] in
private lemma joint {Y : Fin 3 → Ω → ℝ} (hg : ∀ i, HasGaussianLaw (Y i) P)
    (hi : iIndepFun Y P) :
    HasGaussianLaw (fun ω => (fun _ : Unit => average Y ω, differences Y ω)) P := by
  let e (i : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let a := (1 / 3 : ℝ) • (e 0 + e 1 + e 2)
  let L := (ContinuousLinearMap.pi fun _ : Unit => a).prod
    (ContinuousLinearMap.pi fun i : Pair => e i.1 - e i.2)
  exact (hi.hasGaussianLaw hg).map_fun L

/-- Equal means are unnecessary. Index 0 denotes the first result. -/
theorem independent_parts {Y : Fin 3 → Ω → ℝ} (hg : ∀ i, HasGaussianLaw (Y i) P)
    (hi : iIndepFun Y P) {v : ℝ} (hv : 0 < v) (he : ∀ i, Var[Y i; P] = v) :
    IndepFun (average Y) (Y 0 - Y 1) P ∧
    ¬ IndepFun (average Y) (Y 0) P ∧
    IndepFun (average Y) (spread Y) P ∧
    ¬ IndepFun (Y 0 - Y 1) (Y 1 - Y 2) P ∧
    cov[average Y, Y 0; P] = v / 3 ∧ cov[Y 0 - Y 1, Y 1 - Y 2; P] = -v ∧
    IndepFun (average Y) (differences Y) P ∧
    ∀ w : Fin 3 → ℝ, (∑ i, w i) = 0 → (∑ i, (1 / 3 : ℝ) * w i) = 0 := by
  have lp (i) := (hg i).memLp_two
  have la : MemLp (average Y) 2 P := (((lp 0).add (lp 1)).add (lp 2)).const_smul _
  have c (i j : Fin 3) : cov[Y i, Y j; P] = if i = j then v else 0 := by
    by_cases h : i = j
    · subst j
      rw [covariance_self (hg i).aemeasurable, he, ite_eq_left rfl]
    rw [ite_eq_right h]
    exact (hi.indepFun h).covariance_eq_zero (lp _) (lp _)
  have ca (i) : cov[average Y, Y i; P] = v / 3 := by
    rw [average, covariance_smul_left, covariance_add_left ((lp 0).add (lp 1)) (lp 2) (lp i),
      covariance_add_left (lp 0) (lp 1) (lp i), c, c, c]
    fin_cases i <;> norm_num <;> ring
  have cd : cov[Y 0 - Y 1, Y 1 - Y 2; P] = -v := by
    rw [covariance_sub_sub (lp 0) (lp 1) (lp 1) (lp 2), c, c, c, c]
    norm_num
  have all : IndepFun (average Y) (differences Y) P := by
    have h := HasGaussianLaw.indepFun_of_covariance_eval
      (X := fun _ : Unit => average Y) (Y := fun p : Pair => Y p.1 - Y p.2)
      (joint hg hi) (fun _ p => by rw [covariance_sub_right la (lp _) (lp _), ca, ca, sub_self])
    exact h.comp (measurable_pi_apply ()) measurable_id
  refine ⟨?_, ?_, ?_, ?_, ca 0, cd, all, ?_⟩
  · exact all.comp measurable_id (measurable_pi_apply (0,1))
  · intro h
    linarith [h.covariance_eq_zero la (lp 0), ca 0]
  · have eq : spread Y = width ∘ differences Y := by
      funext ω
      simp only [Function.comp_apply, width, differences, max_sub_sub_right, min_sub_sub_right,
        spread]
      ring
    rw [eq]
    exact all.comp measurable_id (show Measurable width by unfold width; fun_prop)
  · intro h
    linarith [h.covariance_eq_zero ((lp 0).sub (lp 1)) ((lp 1).sub (lp 2))]
  · intro w hw
    rw [← Finset.mul_sum, hw, mul_zero]

end
end Arche.Lessons.Astra.ClaimsDevProbLineResidualThreeAngles2.Gaussian
