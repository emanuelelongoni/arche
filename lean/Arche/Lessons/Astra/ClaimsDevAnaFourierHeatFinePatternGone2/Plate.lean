import Mathlib


namespace Arche.Lessons.Astra.ClaimsDevAnaFourierHeatFinePatternGone2.Plate

open InnerProductSpace Metric Real
noncomputable section

def edge (x : ℝ) : ℂ := Complex.exp (↑(2*π*x : ℝ) * Complex.I)
def dataAt (x : ℝ) := 4 + 6*cos (2*π*x) + 8*cos (4*π*x)
def P (z : ℂ) := (4 + 6*z + 8*z^2 : ℂ).re

private lemma unique {u v : ℂ → ℝ} (hu : HarmonicContOnCl u (ball 0 1))
    (hv : HarmonicContOnCl v (ball 0 1)) (h : ∀ x, u (edge x) = v (edge x))
    (z : ℂ) (hz : z ∈ ball (0:ℂ) 1) : u z = v z := by
  rw [← hu.circleAverage_poissonKernel_smul hz, ← hv.circleAverage_poissonKernel_smul hz]
  apply circleAverage_congr_sphere
  intro w hw
  have hn : ‖w‖ = 1 := by simpa using hw
  have e : edge (w.arg / (2*π)) = w := by
    unfold edge
    rw [mul_div_cancel₀ _ (by positivity : 2*π ≠ 0)]
    simpa [hn] using w.norm_mul_exp_arg_mul_I
  have b := h (w.arg / (2*π))
  rw [e] at b
  simp [b]

private lemma solves : HarmonicContOnCl P (ball 0 1) ∧ ∀ x, P (edge x) = dataAt x := by
  constructor
  · have h : HarmonicOnNhd P (closure (ball (0:ℂ) 1)) := by
      intro z _
      exact (show AnalyticAt ℂ (fun w : ℂ => 4 + 6*w + 8*w^2) z by fun_prop).harmonicAt_re
    exact h.harmonicContOnCl
  · intro x
    have e : (edge x)^2 = Complex.exp (↑(4*π*x:ℝ) * Complex.I) := by
      unfold edge
      rw [sq,← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [P,e]
    rw [edge,Complex.exp_ofReal_mul_I,Complex.exp_ofReal_mul_I]
    simp [dataAt, -Complex.ofReal_mul, -Complex.ofReal_cos, -Complex.ofReal_sin]

private lemma sample {u : ℂ → ℝ} (hu : HarmonicContOnCl u (ball 0 1))
    (h : ∀ x, u (edge x) = dataAt x) :
    u 0 = 4 ∧ u (1/2) = 9 ∧ u (-1/2) = 3 := by
  have e := unique hu solves.1 (fun x => (h x).trans (solves.2 x).symm)
  rw [e 0 (by simp),e (1/2) (by norm_num [norm_div]),e (-1/2) (by norm_num [norm_div])]
  norm_num [P, sq,Complex.div_re,Complex.div_im,Complex.normSq_apply]

theorem disc_values :
    (∀ u : ℂ → ℝ, HarmonicContOnCl u (ball 0 1) → (∀ x, u (edge x) = dataAt x) →
      u 0 = 4 ∧ u (1/2) = 9 ∧ u (-1/2) = 3) ∧
    (∀ u : ℂ → ℂ, HarmonicContOnCl u (ball 0 1) → (∀ x, u (edge x) = ↑(dataAt x)) →
      u 0 = 4 ∧ u (1/2) = 9 ∧ u (-1/2) = 3) := by
  refine ⟨fun _ => sample, ?_⟩
  intro u hu h
  have re := sample (hu.comp_CLM Complex.reCLM) (fun x => by simp [h])
  have im (z : ℂ) (hz : z ∈ ball (0:ℂ) 1) : (u z).im = 0 :=
    unique (hu.comp_CLM Complex.imCLM) (harmonicContOnCl_const (c := 0))
      (fun x => by simp [h]) z hz
  change (u 0).re = 4 ∧ (u (1/2)).re = 9 ∧ (u (-1/2)).re = 3 at re
  exact ⟨Complex.ext (by simpa using re.1) (by simpa using im 0 (by simp)),
    Complex.ext (by simpa using re.2.1) (by simpa using im (1/2) (by norm_num [norm_div])),
    Complex.ext (by simpa using re.2.2) (by simpa using im (-1/2) (by norm_num [norm_div]))⟩

theorem bounds_by_the_weight (u : ℂ → ℝ) (hu : HarmonicContOnCl u (ball 0 1))
    (hn : ∀ w : ℂ, ‖w‖ = 1 → 0 ≤ u w) (hc : u 0 = 6)
    (z : ℂ) (hz : ‖z‖ = 1/2) : 2 ≤ u z ∧ u z ≤ 18 := by
  have inside : z ∈ ball (0:ℂ) 1 := by simp [hz]; norm_num
  have av : circleAverage u 0 1 = 6 :=
    (InnerProductSpace.HarmonicContOnCl.circleAverage_eq (R := 1) (by simpa using hu)).trans hc
  have c : ContinuousOn u (sphere 0 |(1:ℝ)|) := by
    rw [abs_one]
    exact hu.continuousOn_ball.mono sphere_subset_closedBall
  have ck := continuousOn_poissonKernel_sphere
    (show z ∉ sphere (0:ℂ) |(1:ℝ)| by simp [hz])
  have ik : CircleIntegrable (poissonKernel 0 z • u) 0 1 := (ck.smul c).circleIntegrable'
  have ci (t : ℝ) : CircleIntegrable (t • u) 0 1 :=
    (continuousOn_const.smul c).circleIntegrable'
  have b (w : ℂ) (hw : w ∈ sphere (0:ℂ) |(1:ℝ)|) :
      1/3 ≤ poissonKernel 0 z w ∧ poissonKernel 0 z w ≤ 3 := by
    have hw' : ‖w‖ = 1 := by simpa using hw
    have l := norm_sub_norm_le w z
    have r := norm_sub_le w z
    rw [hw',hz] at l r
    simp only [poissonKernel, sub_zero, hw', hz]
    have pos : 0 < ‖w-z‖^2 := pow_pos (by linarith) _
    rw [le_div_iff₀ pos,div_le_iff₀ pos]
    constructor <;> nlinarith
  have lo := circleAverage_mono (ci (1/3)) ik (fun w hw =>
    mul_le_mul_of_nonneg_right (b w hw).1 (hn w (by simpa using hw)))
  have hi := circleAverage_mono ik (ci 3) (fun w hw =>
    mul_le_mul_of_nonneg_right (b w hw).2 (hn w (by simpa using hw)))
  rw [circleAverage_smul,av,hu.circleAverage_poissonKernel_smul inside,smul_eq_mul] at lo hi
  constructor <;> linarith

end

end Arche.Lessons.Astra.ClaimsDevAnaFourierHeatFinePatternGone2.Plate
