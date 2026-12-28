import Arche.Lessons.Astra.ClaimsDevProbLineResidualThreeAngles1.Cutoffs
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevProbLineResidualThreeAngles1.Mass
open Real Shared Quantile ProbabilityTheory

def Near (f : ℝ → ℝ) (c : ℝ) := 0.949 < mass f c ∧ mass f c < 0.951

lemma studentMass (k : ℕ) (hk : 0 < k) (c : ℝ) (hc : 0 < c) :
    mass (pdf k) c = ∫ x in (-c)..c, pdf k x := by
  refine mass_eq ?_ ?_ hc.le
  · unfold pdf
    exact continuous_const.mul (Continuous.rpow_const (by fun_prop) (fun x => Or.inl (by positivity)))
  · intro x
    unfold pdf
    exact mul_pos (div_pos (Gamma_pos_of_pos (by positivity))
      (mul_pos (by positivity) (Gamma_pos_of_pos (by positivity)))) (rpow_pos_of_pos (by positivity) _)

lemma evenTest (k n : ℕ) (hk : 0 < k) (h : (k:ℝ) = 2*(n+1 : ℝ)) (c : ℝ)
    (hc : 0 < c)
    (lo : 0.949^2 < (c^2/(k+c^2))*(Even.q n (1-c^2/(k+c^2)))^2)
    (hi : (c^2/(k+c^2))*(Even.q n (1-c^2/(k+c^2)))^2 < 0.951^2) :
    Near (pdf k) c := by
  have sq := (congrArg (fun x : ℝ => x^2) (studentMass k hk c hc)).trans
    (Even.mass_sq (by exact_mod_cast hk) h c)
  have pos : 0 ≤ mass (pdf k) c := ENNReal.toReal_nonneg
  rw [← sq] at lo hi
  constructor <;> nlinarith

set_option maxHeartbeats 1500000 in
lemma evens : Near (pdf 2) 4.30 ∧ Near (pdf 4) 2.78 ∧
    Near (pdf 10) 2.23 ∧ Near (pdf 30) 2.04 := by
  refine ⟨evenTest 2 0 ?_ ?_ _ ?_ ?_ ?_,evenTest 4 1 ?_ ?_ _ ?_ ?_ ?_,
    evenTest 10 4 ?_ ?_ _ ?_ ?_ ?_,evenTest 30 14 ?_ ?_ _ ?_ ?_ ?_⟩ <;> norm_num [Even.q,Even.a]

/-- Bounds at the printed values and the original rounding claim.
Shared.pdf is the density of prob.line.student (a). -/
theorem certificate :
    (Near (pdf 1) 12.71 ∧ Near (pdf 2) 4.30 ∧ Near (pdf 3) 3.18 ∧
     Near (pdf 4) 2.78 ∧ Near (pdf 10) 2.23 ∧ Near (pdf 30) 2.04 ∧
     Near (gaussianPDFReal 0 1) 1.96) ∧ (type_of% Cutoffs.certificate) := by
  obtain ⟨two,four,ten,thirty⟩ := evens
  refine ⟨⟨?_,two,?_,four,ten,thirty,?_⟩,Cutoffs.certificate⟩
  · rw [Near,studentMass 1 (by decide) _ (by norm_num)]
    exact Odd.printed.1
  · rw [Near,studentMass 3 (by decide) _ (by norm_num)]
    exact Odd.printed.2
  · have c : Continuous (gaussianPDFReal 0 1) := by unfold gaussianPDFReal; fun_prop
    rw [Near,mass_eq c (fun x => gaussianPDFReal_pos _ _ x one_ne_zero) (by norm_num)]
    exact Normal.printed

end Arche.Lessons.Astra.ClaimsDevProbLineResidualThreeAngles1.Mass
