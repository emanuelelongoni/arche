import Mathlib
namespace Arche.Lessons.GammaFunction.Ball
open MeasureTheory Real Set Filter
open scoped ENNReal
noncomputable section

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
def V (n : ℕ) := volume.real (Metric.ball (0 : E n) 1)

lemma coordinates (n : ℕ) :
    (∫ x : E n, exp (- ‖x‖ ^ 2)) = √π ^ n := by
  rw [← (PiLp.volume_preserving_toLp (Fin n)).integral_comp
    (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  have h := integral_fintype_prod_volume_eq_prod (E := fun _ : Fin n => ℝ)
    (fun _ x => exp (-1 * x ^ 2))
  simp_rw [integral_gaussian, div_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_)) h
  change exp (- ‖(WithLp.toLp 2 x : E n)‖^2) = _
  rw [EuclideanSpace.real_norm_sq_eq, ← Finset.sum_neg_distrib, Real.exp_sum]
  simp

def layer (n : ℕ) (x : E n) (s : ℝ) : ℝ≥0∞ :=
  if ‖x‖^2 < s then ENNReal.ofReal (exp (-s)) else 0

lemma column (n : ℕ) (x : E n) :
    (∫⁻ s in Ioi (0:ℝ), layer n x s) = ENNReal.ofReal (exp (- ‖x‖^2)) := by
  change (∫⁻ s in Ioi (0:ℝ), (Ioi (‖x‖^2)).indicator
    (fun t => ENNReal.ofReal (exp (-t))) s) = _
  rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_left.mpr (Ioi_subset_Ioi (sq_nonneg _)),
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi _)
      (Eventually.of_forall fun _ => (exp_pos _).le), integral_exp_neg_Ioi]

lemma level (n : ℕ) [NeZero n] (s : ℝ) (hs : 0 < s) :
    (∫⁻ x : E n, layer n x s) =
      ENNReal.ofReal (exp (-s) * s ^ ((n:ℝ)/2)) * volume (Metric.ball (0:E n) 1) := by
  have eq : (fun x => layer n x s) = (Metric.ball (0:E n) (√s)).indicator
      (fun _ => ENNReal.ofReal (exp (-s))) := by
    funext x
    simp only [layer, indicator, Metric.mem_ball, dist_zero_right, Real.lt_sqrt (norm_nonneg x)]
  rw [eq, lintegral_indicator_const measurableSet_ball,
    Measure.addHaar_ball _ _ (sqrt_nonneg _), finrank_euclideanSpace, Fintype.card_fin,
    ← mul_assoc, ← ENNReal.ofReal_mul (exp_pos _).le, Real.sqrt_eq_rpow,
    ← Real.rpow_mul_natCast hs.le, show 1 / 2 * (n:ℝ) = n/2 by ring]

lemma layers (n : ℕ) [NeZero n] :
    (∫ x : E n, exp (- ‖x‖ ^ 2)) = Gamma ((n:ℝ)/2+1) * V n := by
  have hm : Measurable (Function.uncurry (layer n)) := by
    unfold Function.uncurry layer
    exact Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => (exp_pos _).le)
    (by fun_prop), Gamma_eq_integral (by positivity), add_sub_cancel_right,
    integral_eq_lintegral_of_nonneg_ae _ (by fun_prop)]
  · simp_rw [← column]
    rw [lintegral_lintegral_swap hm.aemeasurable]
    have h := lintegral_congr_ae (μ := volume.restrict (Ioi (0:ℝ)))
      ((ae_restrict_mem measurableSet_Ioi).mono (fun s hs => level n s hs))
    rw [h, lintegral_mul_const _ (by fun_prop), ENNReal.toReal_mul]
    rfl
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact mul_nonneg (exp_pos _).le (Real.rpow_nonneg (le_of_lt hs) _)

/-- ana.gamma.ball.proof-by-a-bell-curve. Product coordinates and exponential layers. -/
theorem bell (n : ℕ) (hn : 1 ≤ n) : V n = π ^ ((n:ℝ)/2) / Gamma ((n:ℝ)/2+1) := by
  let : NeZero n := ⟨by omega⟩
  rw [eq_div_iff (Gamma_pos_of_pos (by positivity)).ne', mul_comm, ← layers, coordinates,
    Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast pi_pos.le, show 1 / 2 * (n:ℝ) = n/2 by ring]

open intervalIntegral

lemma plane (n : ℕ) [NeZero n] :
    V (n+1) = (∫ t in (-1:ℝ)..1, (1-t^2)^((n:ℝ)/2)) * V n := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
  let F : ℝ × (Fin n → ℝ) → E (n+1) := fun z => WithLp.toLp 2 (e z)
  have mp : MeasurePreserving F :=
    (PiLp.volume_preserving_toLp _).comp
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
  have normF (t : ℝ) (x : Fin n → ℝ) :
      ‖F (t,x)‖^2 = t^2 + ‖(WithLp.toLp 2 x : E n)‖^2 := by
    simp [F, e, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ,
      MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
  let S := F ⁻¹' Metric.ball 0 1
  have ms : MeasurableSet S := mp.measurable measurableSet_ball
  have vol : volume S = volume (Metric.ball (0:E (n+1)) 1) :=
    mp.measure_preimage measurableSet_ball.nullMeasurableSet
  have hi : Integrable (S.indicator (1 : ℝ × (Fin n → ℝ) → ℝ)) volume := by
    rw [integrable_indicator_iff ms]
    exact integrableOn_const (by rw [vol]; exact measure_ball_lt_top.ne)
  change volume.real (Metric.ball (0:E (n+1)) 1) = _
  rw [measureReal_def, ← vol, ← measureReal_def, ← integral_indicator_one ms,
    Measure.volume_eq_prod, integral_prod _ hi, ← intervalIntegral.integral_mul_const,
    intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo,
    ← MeasureTheory.integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  have cut (x : Fin n → ℝ) : (t,x) ∈ S ↔ ‖(WithLp.toLp 2 x : E n)‖^2 < 1-t^2 := by
    simp only [S, mem_preimage, Metric.mem_ball, dist_zero_right]
    rw [← sq_lt_sq₀ (norm_nonneg _) zero_le_one, normF]
    constructor <;> intro h <;> linarith
  by_cases ht : t ∈ Ioo (-1:ℝ) 1
  · rw [indicator_of_mem ht]
    have hp : 0 < 1-t^2 := by nlinarith [ht.1, ht.2]
    let A := Metric.ball (0:E n) (√(1-t^2))
    have eq : (fun x => S.indicator (1 : ℝ × (Fin n → ℝ) → ℝ) (t,x)) =
        fun x => A.indicator (1 : E n → ℝ) (WithLp.toLp 2 x) := by
      funext x
      simp only [indicator, cut, A, Metric.mem_ball, dist_zero_right,
        Real.lt_sqrt (norm_nonneg _), Pi.one_apply]
    dsimp only
    rw [eq, (PiLp.volume_preserving_toLp _).integral_comp
      (MeasurableEquiv.toLp 2 _).measurableEmbedding, integral_indicator_one measurableSet_ball,
      measureReal_def, Measure.addHaar_ball _ _ (sqrt_nonneg _), finrank_euclideanSpace,
      Fintype.card_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      sqrt_eq_rpow, ← Real.rpow_mul_natCast hp.le, show 1 / 2 * (n:ℝ) = n/2 by ring]
    rfl
  · rw [indicator_of_notMem ht]
    have h : ∀ x : Fin n → ℝ, (t,x) ∉ S := by
      intro x
      rw [cut]
      simp only [mem_Ioo, not_and_or, not_lt] at ht
      rcases ht with h | h <;> nlinarith [sq_nonneg ‖(WithLp.toLp 2 x : E n)‖]
    simp [indicator_of_notMem (h _)]

def weight (a s : ℝ) := s ^ ((1:ℝ)/2-1) * (1-s)^a

lemma beta (a : ℝ) (ha : 0 < a) :
    (∫ s in (0:ℝ)..1, weight a s) = √π * Gamma (a+1) / Gamma (1/2+(a+1)) := by
  have b := Complex.betaIntegral_eq_Gamma_mul_div ((↑((1:ℝ)/2)):ℂ) (↑(a+1:ℝ))
    (by simp) (by simp; positivity)
  rw [← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    Gamma_one_half_eq] at b
  apply Complex.ofReal_injective
  rw [Complex.ofReal_div, Complex.ofReal_mul, ← b, ← intervalIntegral.integral_ofReal]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le zero_le_one] at hs
  simp only [weight]
  rw [ Complex.ofReal_mul, Complex.ofReal_cpow hs.1,
    Complex.ofReal_cpow (sub_nonneg.mpr hs.2)]
  push_cast
  ring_nf

lemma squareSub (a : ℝ) (ha : 0 < a) :
    (∫ t in (-1:ℝ)..1, (1-t^2)^a) = ∫ s in (0:ℝ)..1, weight a s := by
  let f := fun t : ℝ => (1-t^2)^a
  have c : Continuous f := by unfold f; fun_prop (disch := positivity)
  have neg := intervalIntegral.integral_comp_neg f (a := (0:ℝ)) (b := 1)
  simp only [f, neg_sq, neg_zero] at neg
  have sub := integral_comp_mul_deriv_of_deriv_nonneg (a := (0:ℝ)) (b := 1)
    (f := fun t => t^2) (f' := fun t => 2*t) (g := weight a)
    (by fun_prop) (fun t _ => by simpa using hasDerivAt_pow 2 t)
    (fun t ht => by simp at ht; exact mul_nonneg (by norm_num) ht.1.le)
  rw [zero_pow (by decide : 2 ≠ 0), one_pow] at sub
  rw [← sub, ← integral_add_adjacent_intervals (c.intervalIntegrable (-1) 0)
    (c.intervalIntegrable 0 1), ← neg, ← integral_add (c.intervalIntegrable 0 1)
    (c.intervalIntegrable 0 1)]
  apply intervalIntegral.integral_congr_ae
  filter_upwards with t ht
  rw [uIoc_of_le zero_le_one] at ht
  have ht' := ht.1
  simp only [f, Function.comp_apply, weight]
  rw [show (1:ℝ)/2-1 = -(1/2) by ring, Real.rpow_neg (sq_nonneg _),
    ← sqrt_eq_rpow, sqrt_sq ht'.le]
  field_simp
  ring

lemma line : V 1 = 2 := by
  let F : ℝ → E 1 := fun t => WithLp.toLp 2 (fun _ => t)
  have mp : MeasurePreserving F :=
    (PiLp.volume_preserving_toLp _).comp (volume_preserving_funUnique (Fin 1) ℝ).symm
  have eq : F ⁻¹' Metric.ball 0 1 = Metric.ball (0:ℝ) 1 := by
    ext x
    simp only [mem_preimage, Metric.mem_ball, dist_zero_right]
    rw [← sq_lt_sq₀ (norm_nonneg _) zero_le_one,
      ← sq_lt_sq₀ (norm_nonneg x) zero_le_one, EuclideanSpace.real_norm_sq_eq]
    simp [F]
  rw [V, measureReal_def, ← mp.measure_preimage measurableSet_ball.nullMeasurableSet,
    eq, ← measureReal_def, Real.volume_real_ball zero_le_one, mul_one]

/-- ana.gamma.ball.proof-by-slices. Fubini, the square substitution and induction. -/
theorem slices (n : ℕ) (hn : 1 ≤ n) : V n = π ^ ((n:ℝ)/2) / Gamma ((n:ℝ)/2+1) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [line, Nat.cast_one, Gamma_add_one (by norm_num), Gamma_one_half_eq, ← sqrt_eq_rpow]
    field_simp
  | succ n hn ih =>
    let : NeZero n := ⟨by omega⟩
    have hp : 0 < (n:ℝ)/2 := by positivity
    rw [plane, squareSub _ hp, beta _ hp, ih, Nat.cast_succ, add_div,
      Real.rpow_add pi_pos, ← sqrt_eq_rpow,
      show 1/2+((n:ℝ)/2+1) = n/2+1/2+1 by ring]
    have h := (Gamma_pos_of_pos (show 0 < (n:ℝ)/2+1 by positivity)).ne'
    field_simp

def value (n : ℕ) := π ^ ((n:ℝ)/2) / Gamma ((n:ℝ)/2+1)

lemma evaluations : value 1 = 2 ∧ value 2 = π ∧ value 3 = 4/3*π ∧ value 4 = π^2/2 := by
  have eq (n : ℕ) : value n = √π ^ n / Gamma ((n:ℝ)/2+1) := by
    rw [value, sqrt_eq_rpow, ← Real.rpow_mul_natCast pi_pos.le, show 1/2*(n:ℝ) = n/2 by ring]
  simp only [eq, Nat.cast_ofNat, Nat.cast_one, pow_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Gamma_add_one (by norm_num), Gamma_one_half_eq]
    field_simp
  · rw [sq_sqrt pi_pos.le, div_self (by norm_num), Gamma_add_one one_ne_zero, Gamma_one]
    norm_num
  · rw [Gamma_add_one (by norm_num), show (3:ℝ)/2 = 1/2+1 by norm_num,
      Gamma_add_one (by norm_num), Gamma_one_half_eq, pow_succ, sq_sqrt pi_pos.le]
    field_simp
    ring
  · rw [show (4:ℝ)/2 = 1+1 by norm_num, Gamma_add_one (by norm_num),
      Gamma_add_one one_ne_zero, Gamma_one, show 4 = 2*2 by decide, pow_mul,
      sq_sqrt pi_pos.le]
    ring

/-- ana.gamma.ball.proof-by-a-bell-curve, the first four volumes. -/
theorem bellValues : V 1 = 2 ∧ V 2 = π ∧ V 3 = 4/3*π ∧ V 4 = π^2/2 := by
  rw [bell 1 (by decide), bell 2 (by decide), bell 3 (by decide), bell 4 (by decide)]
  exact evaluations

/-- ana.gamma.ball.proof-by-slices, the first four volumes. -/
theorem sliceValues : V 1 = 2 ∧ V 2 = π ∧ V 3 = 4/3*π ∧ V 4 = π^2/2 := by
  rw [slices 1 (by decide), slices 2 (by decide), slices 3 (by decide), slices 4 (by decide)]
  exact evaluations

end
end Arche.Lessons.GammaFunction.Ball
