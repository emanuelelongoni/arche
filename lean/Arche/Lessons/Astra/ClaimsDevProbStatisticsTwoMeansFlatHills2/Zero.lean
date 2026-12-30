import Arche.Lessons.Astra.ClaimsDevProbStatisticsTwoMeansFlatHills2.Average

/-! Consequences of an energy bound on a unit ball and the one-dimensional cutoff. -/

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevProbStatisticsTwoMeansFlatHills2.Zero

open MeasureTheory hiding pdf
open ProbabilityTheory Set Metric Filter
open scoped Topology ENNReal RealInnerProductSpace

set_option maxHeartbeats 600000

open Arche.Lessons.Astra.ClaimsDevProbStatisticsTwoMeansFlatHills2.Shared
variable {d : ℕ}

open Middle Average

def disc (d : ℕ) := closedBall (0 : V d) 1

def Cheap (d : ℕ) := ∀ ε : ℝ, 0 < ε → ∃ u : V d → ℝ, ContDiff ℝ 1 u ∧
  HasCompactSupport u ∧ (∀ t ∈ disc d, u t = 1) ∧ energy u < ε

variable {δ : V d → V d}

lemma nonneg (h : Safe δ) (t : V d) : 0 ≤ gain δ t := sub_nonneg.mpr (h.2.2 t)

lemma ball_integrable (h : Safe δ) : IntegrableOn (gain δ) (disc d) := by
  let b : ContDiffBump (0 : V d) := ⟨1, 2, one_pos, one_lt_two⟩
  have hb := (gain_bound h b b.contDiff b.hasCompactSupport).1
  apply hb.integrableOn.congr_fun _ measurableSet_closedBall
  intro t ht
  simp only [b.one_of_mem_closedBall (show t ∈ closedBall 0 b.rIn from ht), one_pow, mul_one]

lemma ball_bound (h : Safe δ) (ch : Cheap d) : (∫ t in disc d, gain δ t) ≤ 0 := by
  by_contra! hpos
  obtain ⟨u, hu, hc, ho, he⟩ := ch _ (div_pos hpos (by norm_num : (0:ℝ) < 4))
  obtain ⟨hi, hle⟩ := gain_bound h u hu hc
  have cmp : (∫ t in disc d, gain δ t) ≤ 4 * energy u := by
    calc
      _ = ∫ t in disc d, gain δ t * u t ^ 2 := by
        apply setIntegral_congr_fun measurableSet_closedBall
        intro t ht
        simp only [ho t ht, one_pow, mul_one]
      _ ≤ _ := (setIntegral_le_integral hi
        (.of_forall fun t => mul_nonneg (nonneg h t) (sq_nonneg _))).trans hle
  linarith

lemma zero_at (h : Safe δ) (he : (∫ t in disc d, gain (halfway δ) t) ≤ 0) :
    ∃ t ∈ disc d, gain (halfway δ) t = 0 ∧ separation δ t = 0 := by
  obtain ⟨hm, hl⟩ := middle h
  have eq := he.antisymm (integral_nonneg (nonneg hm))
  have a := (integral_eq_zero_iff_of_nonneg_ae (.of_forall (nonneg hm))
    (ball_integrable hm)).mp eq
  have hn : volume (disc d) ≠ 0 := (measure_closedBall_pos volume _ one_pos).ne'
  let : NeZero (volume.restrict (disc d)) := ⟨Measure.restrict_eq_zero.not.mpr hn⟩
  obtain ⟨t, ht, ht'⟩ := ((ae_restrict_mem (show MeasurableSet (disc d) from
    measurableSet_closedBall)).and a).exists
  change gain (halfway δ) t = 0 at ht'
  have l : 0 ≤ separation δ t := integral_nonneg fun _ => sq_nonneg _
  exact ⟨t, ht, ht', by linarith [hl t]⟩

lemma cheap_line : Cheap 1 := by
  intro ε hε
  let b : ContDiffBump (0 : V 1) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨r, hr⟩ := exists_gt (max (1:ℝ) (energy b / ε))
  have hr₁ := (max_lt_iff.mp hr).1
  have hr₀ : 0 < r := by linarith
  let u := fun t => b (r⁻¹ • t)
  have hc : HasCompactSupport u :=
    b.hasCompactSupport.comp_homeomorph (Homeomorph.smulOfNeZero r⁻¹ (by positivity))
  refine ⟨u, b.contDiff.comp (contDiff_const_smul _), hc, ?_, ?_⟩
  · intro t ht
    apply b.one_of_mem_closedBall
    change t ∈ closedBall 0 1 at ht
    rw [mem_closedBall, dist_zero_right] at ht
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
    apply (inv_mul_le_iff₀ hr₀).mpr
    change ‖t‖ ≤ r * 1
    linarith
  · have eq : energy u = energy b / r := by
      unfold energy u
      simp only [Parts.grad_norm, fderiv_comp_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume
        (fun x => ‖fderiv ℝ b x‖ ^ 2) hr₀.le]
      simp only [V, finrank_euclideanSpace_fin, smul_eq_mul, pow_one]
      field_simp
    rw [eq, div_lt_iff₀ hr₀, mul_comm]
    exact (div_lt_iff₀ hε).mp (max_lt_iff.mp hr).2

lemma admissible {δ : V 1 → V 1} (h : Safe δ) :
    δ =ᵐ[volume] id ∧ ∀ t, cost δ t = 1 := by
  obtain ⟨_, _, _, he⟩ := zero_at h (ball_bound (middle h).1 cheap_line)
  have ha := agree h he
  exact ⟨ha, fun t => by simpa using cost_eq ha t⟩

end Arche.Lessons.Astra.ClaimsDevProbStatisticsTwoMeansFlatHills2.Zero
