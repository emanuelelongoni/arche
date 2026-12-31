import Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe1.Shared

/-! Coordinate rotations preserve surface integrals. Their generators are the polynomial operators L. -/

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe1.Rotate

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology ENNReal

set_option maxHeartbeats 600000

open Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe1.Shared
open Real MvPolynomial Arche.Lessons.Brownian.SphereUnique


variable (i j : Fin 3)

def turn (t : ℝ) (x : E) : E := WithLp.toLp 2 fun k =>
  if k = i then cos t * x i - sin t * x j else
  if k = j then sin t * x i + cos t * x j else x k

lemma turn_zero (x : E) : turn i j 0 x = x := by
  ext k
  by_cases h : k = i
  · simp [turn, h]
  by_cases h' : k = j
  · subst k; simp [turn, h]
  · simp [turn, h, h']

lemma turn_norm (h : i ≠ j) (t : ℝ) (x : E) : ‖turn i j t x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have a (k m : Fin 3) := congrArg (fun z : ℝ => z * (x k ^ 2 + x m ^ 2))
    (Real.sin_sq_add_cos_sq t)
  fin_cases i <;> fin_cases j <;> simp_all only [Fin.zero_eta, Fin.mk_one, ne_eq, not_true_eq_false,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, turn]
  all_goals
    norm_num
    first | linarith only [a 0 1] | linarith only [a 0 2] | linarith only [a 1 2]

def iso (h : i ≠ j) (t : ℝ) : E ≃ₗᵢ[ℝ] E :=
  let li : E →ₗᵢ[ℝ] E := {
    toFun := turn i j t
    map_add' := by
      intro x y
      ext k
      simp only [turn, PiLp.add_apply, PiLp.toLp_apply]
      split_ifs <;> ring
    map_smul' := by
      intro r x
      ext k
      simp only [turn, PiLp.smul_apply, PiLp.toLp_apply, RingHom.id_apply, smul_eq_mul]
      split_ifs <;> ring
    norm_map' := turn_norm i j h t }
  li.toLinearIsometryEquiv rfl

lemma invariant (h : i ≠ j) (t : ℝ) (p : Poly) :
    (∫ x : S, ev (turn i j t x.val) p ∂σ) = ∫ x, value p x ∂σ := by
  let R := iso i j h t
  have key : (∫ x, ev (R x) p ∂uniform 3) = ∫ x, ev x p ∂uniform 3 := by
    rw [← integral_map R.continuous.measurable.aemeasurable (ev_cont p).aestronglyMeasurable,
      uniform_rotate]
  unfold uniform at key
  rw [integral_map measurable_subtypeVal.aemeasurable
      (show Continuous (fun x => ev (R x) p) from (ev_cont p).comp R.continuous).aestronglyMeasurable,
    integral_map measurable_subtypeVal.aemeasurable (ev_cont p).aestronglyMeasurable,
    integral_smul_measure, integral_smul_measure] at key
  have hn : ((σ univ)⁻¹).toReal ≠ 0 := by
    rw [ENNReal.toReal_inv]
    exact inv_ne_zero (ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr
      (Measure.toSphere_ne_zero _)) (measure_ne_top _ _)).ne'
  exact smul_right_injective ℂ hn key

lemma turn_cont : Continuous (fun z : ℝ × S => turn i j z.1 z.2.val) := by
  unfold turn
  refine (PiLp.continuous_toLp _ _).comp ?_
  apply continuous_pi
  intro k
  dsimp only
  split_ifs <;> fun_prop

lemma coord (h : i ≠ j) (x : E) (k : Fin 3) (t : ℝ) :
    HasDerivAt (fun r => turn i j r x k) (if k = i then -turn i j t x j else
      if k = j then turn i j t x i else 0) t := by
  by_cases hi : k = i
  · subst k
    simp only [turn, ↓reduceIte, ite_eq_right h.symm]
    convert (((Real.hasDerivAt_cos t).mul_const (x i)).sub
      ((Real.hasDerivAt_sin t).mul_const (x j))) using 1
    ring
  by_cases hj : k = j
  · subst k
    simp only [turn, ite_eq_right hi, ↓reduceIte]
    convert (((Real.hasDerivAt_sin t).mul_const (x i)).add
      ((Real.hasDerivAt_cos t).mul_const (x j))) using 1
    ring
  · simp only [turn, ite_eq_right hi, ite_eq_right hj]
    exact hasDerivAt_const _ _

lemma differentiate (h : i ≠ j) (p : Poly) (x : E) (t : ℝ) :
    HasDerivAt (fun r => ev (turn i j r x) p) (ev (turn i j t x) (L i j p)) t := by
  have var (k : Fin 3) :
      HasDerivAt (fun r => ev (turn i j r x) (X k)) (ev (turn i j t x) (L i j (X k))) t := by
    have d := (coord i j h x k t).ofReal_comp
    by_cases hi : k = i
    · subst k; simpa [L, h, h.symm] using d
    by_cases hj : k = j
    · subst k; simpa [L, hi, h] using d
    · simpa [L, pderiv_X, Pi.single_apply, hi, hj, Ne.symm hi, Ne.symm hj] using d
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [L, ev_C, pderiv_C, mul_zero, sub_zero, map_zero]
    exact hasDerivAt_const _ _
  | add p q hp hq =>
    rw [show L i j (p + q) = L i j p + L i j q by unfold L; rw [map_add, map_add]; ring]
    simp only [map_add]
    exact hp.add hq
  | mul_X p k hp =>
    rw [show L i j (p * X k) = L i j p * X k + p * L i j (X k) by
      unfold L; rw [pderiv_mul, pderiv_mul]; ring]
    simp only [map_mul, map_add]
    exact hp.mul (var k)

end Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe1.Rotate
