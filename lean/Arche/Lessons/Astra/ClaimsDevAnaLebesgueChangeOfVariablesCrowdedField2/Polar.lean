import Mathlib

open MeasureTheory MeasureTheory.Measure Set Metric Filter Topology
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaLebesgueChangeOfVariablesCrowdedField2.Polar

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
def finitePower (a : ℝ) : Prop :=
  IntegrableOn (fun x : Space 3 => ‖x‖ ^ (-a)) (ball 0 1) volume

lemma criterion (a : ℝ) : finitePower a ↔ a < 3 := by
  unfold finitePower
  rw [integrableOn_fun_norm_addHaar (f := fun r : ℝ => r ^ (-a)) volume]
  have eq : EqOn (fun y : ℝ => y ^ (Module.finrank ℝ (Space 3) - 1) • y ^ (-a))
      (fun y => y ^ (2-a)) (Ioo 0 1) := by
    intro y hy
    simp only [smul_eq_mul,← Real.rpow_natCast y (Module.finrank ℝ (Space 3) - 1),
      ← Real.rpow_add hy.1]
    norm_num [Space,sub_eq_add_neg]
  rw [integrableOn_congr_fun eq measurableSet_Ioo,
    intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
  constructor <;> intro h <;> linarith

theorem which_powers :
    finitePower 1 ∧ finitePower 2 ∧ ¬finitePower 3 ∧ ¬finitePower 4 := by
  norm_num [criterion]

/-- Probability that the distance to the centre is at most r under normalized volume. -/
def chance {n : ℕ} (c : Space n) (r : ℝ) : ℝ :=
  volume.real (closedBall c 1 ∩ {x | dist x c ≤ r}) / volume.real (closedBall c 1)

lemma law {n : ℕ} (c : Space n) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    chance c r = r ^ n := by
  have ne : volume.real (closedBall (0 : Space n) 1) ≠ 0 :=
    (ENNReal.toReal_pos (measure_closedBall_pos volume _ zero_lt_one).ne'
      measure_closedBall_lt_top.ne).ne'
  change volume.real (closedBall c 1 ∩ closedBall c r) / volume.real (closedBall c 1) = _
  rw [inter_eq_right.mpr (closedBall_subset_closedBall hr.2),
    volume.addHaar_real_closedBall' c hr.1,volume.addHaar_real_closedBall_center c,
    mul_div_cancel_right₀ _ ne]
  simp [Space]

lemma density (c : Space 3) {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (chance c) (3*r^2) r := by
  have d : HasDerivAt (fun t : ℝ => t^3) (3*r^2) r := by
    simpa using! (hasDerivAt_id' r).pow 3
  apply d.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hr.1 hr.2] with x hx
  exact law c (Ioo_subset_Icc_self hx)

theorem grains_in_a_ball (c : Space 2) (d : Space 3) :
    chance c (1/2) = 2/8 ∧ chance d (1/2) = 1/8 ∧
    HasDerivAt (chance d) (3/4) (1/2) := by
  have hr : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := by norm_num
  rw [law c (Ioo_subset_Icc_self hr),law d (Ioo_subset_Icc_self hr)]
  exact ⟨by norm_num,by norm_num,by convert density d hr using 1; norm_num⟩

end Arche.Lessons.Astra.ClaimsDevAnaLebesgueChangeOfVariablesCrowdedField2.Polar
end
