import Arche.Lessons.Astra.ClaimsDevProbLineResidualThreeAngles1.Quantile
import Arche.Lessons.Astra.ClaimsDevProbLineResidualThreeAngles1.Odd
import Arche.Lessons.Astra.ClaimsDevProbLineResidualThreeAngles1.Even
import Arche.Lessons.Astra.ClaimsDevProbLineResidualThreeAngles1.Normal

namespace Arche.Lessons.Astra.ClaimsDevProbLineResidualThreeAngles1.Cutoffs
open Real Shared Quantile ProbabilityTheory

lemma student {k : ℕ} (hk : 0 < k) {c : ℝ} (hc : 0.005 < c)
    (hb : bracket (pdf k) c) : Rounded (pdf k) c := by
  refine rounded ?_ ?_ hc hb
  · unfold pdf
    exact continuous_const.mul (Continuous.rpow_const (by fun_prop) (fun x => Or.inl (by positivity)))
  · intro x
    unfold pdf
    exact mul_pos (div_pos (Gamma_pos_of_pos (by positivity))
      (mul_pos (by positivity) (Gamma_pos_of_pos (by positivity)))) (rpow_pos_of_pos (by positivity) _)

lemma gaussian : Rounded (gaussianPDFReal 0 1) 1.96 := by
  refine rounded ?_ (fun x => gaussianPDFReal_pos _ _ x one_ne_zero) (by norm_num) ?_
  · unfold gaussianPDFReal
    fun_prop
  · unfold bracket
    rw [show (1.96:ℝ)-0.005 = 1.955 by norm_num,show (1.96:ℝ)+0.005 = 1.965 by norm_num]
    exact Normal.endpoints

/-- Each symmetric interval has probability 0.95 at exactly one nonnegative
radius. Every such radius lies strictly within 0.005 of its table entry.
The Student density is the one in prob.line.student (a). -/
theorem certificate :
    Rounded (pdf 1) 12.71 ∧ Rounded (pdf 2) 4.30 ∧ Rounded (pdf 3) 3.18 ∧
    Rounded (pdf 4) 2.78 ∧ Rounded (pdf 10) 2.23 ∧ Rounded (pdf 30) 2.04 ∧
    Rounded (gaussianPDFReal 0 1) 1.96 := by
  obtain ⟨one,three⟩ := Odd.endpoints
  obtain ⟨two,four,ten,thirty⟩ := Even.endpoints
  refine ⟨student ?_ ?_ one, student ?_ ?_ two, student ?_ ?_ three,
    student ?_ ?_ four, student ?_ ?_ ten, student ?_ ?_ thirty, gaussian⟩ <;> norm_num

end Arche.Lessons.Astra.ClaimsDevProbLineResidualThreeAngles1.Cutoffs

