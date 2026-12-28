import Arche.Lessons.Astra.GeoCurvesCurves3.Shared

/-! Horizontal slices give a direct area identity for both paths, including the cusps. The substitution uses the increasing right half of the curve. -/

noncomputable section
namespace Arche.Lessons.Astra.GeoCurvesCurves3.Slices

open Set Metric Filter Topology
open scoped unitInterval
open Real Function MeasureTheory Bornology Arche.Lessons.SecondProofs.Curves Shared
open scoped Classical
set_option maxHeartbeats 650000
set_option linter.unusedSectionVars false

variable (F G : Axis)

def width (y : ℝ) := F.e (√(1 - (G.e.symm y)^2))

lemma slices :
    inner F G = (Prod.swap ∘ Complex.measurableEquivRealProd) ⁻¹'
      regionBetween (-width F G) (width F G) (Ioo (G.e (-1)) (G.e 1)) := by
  ext z
  change radius F G z < 1 ↔
    (G.e (-1) < z.im ∧ z.im < G.e 1) ∧ -width F G z.im < z.re ∧ z.re < width F G z.im
  have h : 0 ≤ radius F G z := norm_nonneg _
  rw [← sq_lt_sq₀ h zero_le_one,radius_sq,one_pow,width,← F.neg,
    ← F.e.lt_symm_apply,← F.e.symm_apply_lt,← G.e.lt_symm_apply,← G.e.symm_apply_lt,
    ← abs_lt,← abs_lt,Real.lt_sqrt (abs_nonneg _),sq_abs]
  constructor
  · intro l
    exact ⟨by rw [← sq_lt_sq₀ (abs_nonneg _) zero_le_one,sq_abs]; nlinarith [sq_nonneg (F.e.symm z.re)],
      by linarith⟩
  · rintro ⟨_,u⟩; linarith

lemma cw : Continuous (width F G) :=
  F.e.continuous.comp ((continuous_const.sub (G.e.symm.continuous.pow 2)).sqrt)

lemma measure : volume (inner F G) =
    ENNReal.ofReal (∫ y in G.e (-1)..G.e 1, 2 * width F G y) := by
  have preserve : MeasurePreserving (Prod.swap ∘ Complex.measurableEquivRealProd)
      volume ((volume : Measure ℝ).prod volume) :=
    Measure.measurePreserving_swap.comp Complex.volume_preserving_equiv_real_prod
  have c := cw F G
  have k : IntegrableOn (width F G) (Ioo (G.e (-1)) (G.e 1)) volume :=
    c.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have ht : G.e (-1) ≤ G.e 1 := G.e.monotone (by norm_num)
  rw [slices,preserve.measure_preimage
    (measurableSet_regionBetween c.neg.measurable c.measurable measurableSet_Ioo).nullMeasurableSet,
    volume_regionBetween_eq_integral k.neg k measurableSet_Ioo,intervalIntegral.integral_of_le ht]
  · congr 1
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro x _
    simp only [Pi.sub_apply,Pi.neg_apply]
    ring
  · intro x _
    have a : 0 ≤ width F G x := by rw [← F.zero]; exact F.e.monotone (Real.sqrt_nonneg _)
    change -width F G x ≤ _
    exact neg_le_self a

lemma right (t : ℝ) (ht : t ∈ Icc (-(π/2)) (π/2)) :
    width F G (G.e (sin t)) = F.e (cos t) := by
  rw [width,G.e.symm_apply_apply,show 1 - sin t ^ 2 = cos t ^ 2 by linarith [sin_sq_add_cos_sq t],Real.sqrt_sq (cos_nonneg_of_mem_Icc ht)]

lemma twice {f : ℝ → ℝ} (p : Periodic f π) (c : Continuous f) :
    (∫ t in (0:ℝ)..2*π, f t) = 2 * ∫ t in (-(π/2))..π/2, f t := by
  have a := p.intervalIntegral_add_eq 0 (-(π/2))
  have b := p.intervalIntegral_add_eq π (-(π/2))
  rw [zero_add,show -(π/2)+π = π/2 by ring] at a
  rw [show -(π/2)+π = π/2 by ring,← two_mul] at b
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (c.intervalIntegrable (0:ℝ) π) (c.intervalIntegrable π (2*π)),a,b,two_mul]

theorem area {d : ℝ → ℝ} (dy : ∀ t, HasDerivAt (fun t => G.e (sin t)) (d t) t)
    (cd : Continuous d) (p : Periodic (fun t => F.e (cos t) * d t) π) :
    volume (inner F G) = ENNReal.ofReal (∫ t in (0:ℝ)..2*π, F.e (cos t) * d t) := by
  have sub := intervalIntegral.integral_comp_mul_deriv (a := -(π/2)) (b := π/2)
    (fun t _ => dy t) cd.continuousOn ((continuous_const (y := (2:ℝ))).mul (cw F G))
  simp only [sin_neg,sin_pi_div_two,Pi.mul_apply,comp_apply] at sub
  rw [measure,← sub,twice p ((F.e.continuous.comp continuous_cos).mul cd),
    ← intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le (by linarith [pi_pos])] at ht
  dsimp only
  rw [right F G t ht,mul_assoc]

end Arche.Lessons.Astra.GeoCurvesCurves3.Slices
