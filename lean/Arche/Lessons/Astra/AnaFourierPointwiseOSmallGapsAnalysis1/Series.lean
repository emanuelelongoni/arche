import Arche.Lessons.Astra.AnaFourierPointwiseOSmallGapsAnalysis1.Shared

/-! Step 5. Integrate the power series on the first arch using the summable uniform majorant obtained by evaluating absolute values at π. -/

noncomputable section
namespace Arche.Lessons.Astra.AnaFourierPointwiseOSmallGapsAnalysis1.Series

open Set Metric Filter Topology
open scoped unitInterval
open Real Function _root_.MeasureTheory Shared
open scoped Classical
set_option maxHeartbeats 650000


open scoped Nat
def term (j : ℕ) (u : ℝ) := (-1:ℝ)^j * u^(2*j) / ↑(2*j+1)!
def whole (j : ℕ) := π^(2*j+1) / ((2*(j:ℝ)+1) * ↑(2*j+1)!)

lemma perPoint {u : ℝ} (p : 0 < u) : HasSum (fun j => term j u) (sinc u) := by
  rw [sinc_of_ne_zero p.ne']
  refine ((Real.hasSum_sin u).div_const u).congr_fun fun j => ?_
  unfold term
  rw [pow_succ]
  field_simp

lemma norm_term (j : ℕ) {u : ℝ} (h : 0 ≤ u) :
    ‖term j u‖ = u^(2*j) / ↑(2*j+1)! := by
  simp [term,norm_div,norm_mul,norm_pow,Real.norm_of_nonneg h]

lemma majorant : Summable (fun j => ‖term j π‖) := (perPoint pi_pos).summable.norm

lemma integral (j : ℕ) : (∫ u in (0:ℝ)..π, term j u) = (-1:ℝ)^j * whole j := by
  unfold term whole
  rw [intervalIntegral.integral_div,intervalIntegral.integral_const_mul,integral_pow,
    zero_pow (Nat.succ_ne_zero _),sub_zero]
  push_cast
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem series : HasSum (fun j => (-1:ℝ)^j * whole j) S := by
  have b (j) (t : ℝ) (ht : t ∈ uIoc (0:ℝ) π) : ‖term j t‖ ≤ ‖term j π‖ := by
    rw [uIoc_of_le pi_pos.le] at ht
    rw [norm_term j ht.1.le,norm_term j pi_pos.le]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ ht.1.le ht.2 _) (by positivity)
  have s : HasSum (fun j => ∫ t in (0:ℝ)..π, term j t) S := by
    unfold S
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun j _ => ‖term j π‖) (fun j => ?_) (fun j => Eventually.of_forall (b j))
      (Eventually.of_forall fun _ _ => majorant) intervalIntegrable_const ?_
    · exact (show Continuous (term j) by unfold term; fun_prop).aestronglyMeasurable
    · apply Eventually.of_forall
      intro t ht
      rw [uIoc_of_le pi_pos.le] at ht
      exact perPoint ht.1
  simpa only [integral] using s

lemma decreasing : StrictAnti whole := by
  refine strictAnti_nat_of_succ_lt fun j => ?_
  have k : π^2 * (2*(j:ℝ)+1) < (2*(j:ℝ)+2) * (2*(j:ℝ)+3)^2 := by
    have q : π^2 < 16 := by nlinarith [pi_lt_four,pi_pos]
    refine lt_of_lt_of_le (mul_lt_mul_of_pos_right q (by positivity : 0 < 2*(j:ℝ)+1)) ?_
    nlinarith [show 0 ≤ (j:ℝ)^3 by positivity, Nat.cast_nonneg (α := ℝ) j]
  have fact : (2*(j+1)+1)! = (2*j+3) * ((2*j+2) * (2*j+1)!) := by
    rw [show 2*(j+1)+1 = (2*j+1+1)+1 by omega,Nat.factorial_succ (2*j+1+1),
      Nat.factorial_succ (2*j+1)]
  unfold whole
  rw [fact,show 2*(j+1)+1 = 2*j+1+2 by omega,pow_add]
  push_cast
  have pos : 0 < (↑(2*j+1)! : ℝ) := by exact_mod_cast Nat.factorial_pos _
  field_simp
  linarith

theorem bracket :
    (∑ j ∈ Finset.range 6, (-1:ℝ)^j * whole j) ≤ S ∧
    S ≤ (∑ j ∈ Finset.range 5, (-1:ℝ)^j * whole j) :=
  ⟨decreasing.antitone.alternating_series_le_tendsto series.tendsto_sum_nat 3,
   decreasing.antitone.tendsto_le_alternating_series series.tendsto_sum_nat 2⟩

end Arche.Lessons.Astra.AnaFourierPointwiseOSmallGapsAnalysis1.Series
