import Arche.Lessons.VectorFields.SelfIntersection
import Arche.Lessons.VectorFields.WhitneyGraustein

/-! A curve with one loop inside (`top.intersections.eg-limacon`). -/

open Set Complex
open scoped Real ComplexConjugate
noncomputable section
namespace Arche.Lessons.VectorFields.Limacon
open Rotation SelfIntersection WhitneyGraustein

/-- The curve `γ(t) = (1 + 2 cos t) e^{it}`. -/
def limacon (t : ℝ) : ℂ := (1 + 2 * Real.cos t : ℝ) * exp (t * I)

/-- The second factor of `γ'`. -/
def factor (t : ℝ) : ℂ := (-2 * Real.sin t : ℝ) + I * (1 + 2 * Real.cos t : ℝ)

lemma exp_re_im (t : ℝ) : exp (t * I) = ⟨Real.cos t, Real.sin t⟩ := by
  apply Complex.ext
  · exact Complex.exp_ofReal_mul_I_re t
  · exact Complex.exp_ofReal_mul_I_im t

lemma derivative (t : ℝ) : HasDerivAt limacon (exp (t * I) * factor t) t := by
  have h1 := (((Real.hasDerivAt_cos t).const_mul 2).const_add 1).ofReal_comp
  have h2 := ((hasDerivAt_id (t : ℂ)).mul_const I).cexp.comp_ofReal
  refine (h1.mul h2).congr_deriv ?_
  simp only [factor, id, one_mul]
  push_cast; ring

lemma factor_eq (t : ℝ) : factor t = I + 2 * I * exp (t * I) := by
  rw [exp_re_im]
  apply Complex.ext <;> simp [factor, -ofReal_cos, -ofReal_sin]

lemma speed (t : ℝ) : ‖exp (t * I) * factor t‖ ^ 2 = 5 + 4 * Real.cos t := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.sq_norm, Complex.normSq_apply]
  simp [factor, -ofReal_cos, -ofReal_sin]
  nlinarith [Real.sin_sq_add_cos_sq t]

lemma tangent_ne (t : ℝ) : exp (t * I) * factor t ≠ 0 := fun h => by
  have := speed t
  rw [h] at this
  norm_num at this
  linarith [Real.neg_one_le_cos t]

lemma continuous_factor : Continuous factor := by unfold factor; fun_prop

lemma deriv_eq : deriv limacon = fun t : ℝ => exp (t * I) * factor t :=
  funext fun t => (derivative t).deriv

lemma smooth : ContDiff ℝ 1 limacon := contDiff_one_iff_deriv.mpr
  ⟨fun t => (derivative t).differentiableAt, by
    rw [deriv_eq]; exact Continuous.mul (by fun_prop) continuous_factor⟩

lemma periodic : Function.Periodic limacon (2 * π) := fun t => by
  simp only [limacon, exp_period, Real.cos_add_two_pi]

/-- *The turns of the tangent.* The second factor turns once, because `0` lies inside the circle
with centre `i` and radius `2`; the first factor turns once too. -/
lemma index_two : rot (deriv limacon) 0 (2 * π) = 2 := by
  have two : (0:ℝ) ≤ 2 * π := by positivity
  have e1 : rot (fun t : ℝ => exp (t * I)) 0 (2 * π) = 1 := by
    have := rot_exp two 1
    simp only [one_mul] at this
    rw [this]; field_simp; ring
  have ne (p : ℝ × ℝ) (hp : p ∈ Icc (0:ℝ) 1 ×ˢ Icc 0 (2 * π)) :
      p.1 * I + 2 * I * exp (p.2 * I) ≠ 0 := fun h => by
    have := congrArg norm (eq_neg_of_add_eq_zero_left h)
    rw [norm_neg, norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, norm_real,
      Real.norm_of_nonneg hp.1.1, Complex.norm_I] at this
    norm_num at this
    linarith [hp.1.2]
  have H := rot_homotopy (H := fun p : ℝ × ℝ => p.1 * I + 2 * I * exp (p.2 * I)) two (by fun_prop)
    ne (fun u _ => by simp only [exp_closed])
  simp only [ofReal_zero, zero_mul, zero_add, ofReal_one, one_mul] at H
  rw [rot_const_mul two (mul_ne_zero two_ne_zero Complex.I_ne_zero) (by fun_prop)
    (fun _ _ => Complex.exp_ne_zero _), e1] at H
  have e2 : rot factor 0 (2 * π) = 1 := (rot_congr fun t _ => factor_eq t).trans H.symm
  rw [deriv_eq, rot_mul two (by fun_prop) (fun _ _ => Complex.exp_ne_zero _)
    continuous_factor.continuousOn (fun t _ => right_ne_zero_of_mul (tangent_ne t)), e1, e2]
  norm_num

lemma cos_third : Real.cos (2 * π / 3) = -(1 / 2) := by
  rw [show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
lemma sin_third : Real.sin (2 * π / 3) = √3 / 2 := by
  rw [show 2 * π / 3 = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
lemma cos_fourth : Real.cos (4 * π / 3) = -(1 / 2) := by
  rw [show 4 * π / 3 = π / 3 + π by ring, Real.cos_add_pi, Real.cos_pi_div_three]
lemma sin_fourth : Real.sin (4 * π / 3) = -(√3 / 2) := by
  rw [show 4 * π / 3 = π / 3 + π by ring, Real.sin_add_pi, Real.sin_pi_div_three]

lemma cos_half {x : ℝ} (h : 0 ≤ x) (k : x < 2 * π) (e : Real.cos x = -(1 / 2)) :
    x = 2 * π / 3 ∨ x = 4 * π / 3 := by
  have pos := Real.pi_pos
  rcases le_total x π with l | l
  · exact .inl (Real.injOn_cos ⟨h, l⟩ ⟨by linarith, by linarith⟩ (e.trans cos_third.symm))
  · right
    have := Real.injOn_cos (x₁ := 2 * π - x) (x₂ := 2 * π / 3) ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ (by rw [Real.cos_two_pi_sub, e, cos_third])
    linarith

/-- *The double point.* -/
lemma double_points : doublePoints limacon (2 * π) = {(2 * π / 3, 4 * π / 3)} := by
  have pos := Real.pi_pos
  ext ⟨s, t⟩
  simp only [doublePoints, mem_ofPred_eq, mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have re := congrArg Complex.re h4
    have im := congrArg Complex.im h4
    simp only [limacon, exp_re_im, re_ofReal_mul, im_ofReal_mul] at re im
    -- compare the directions `e^{is}` and `e^{it}`
    have dir : (1 + 2 * Real.cos s) * Real.sin (t - s) = 0 := by
      rw [Real.sin_sub]
      linear_combination Real.sin t * re - Real.cos t * im
    rcases mul_eq_zero.mp dir with zero | opposite
    · have zero' : 1 + 2 * Real.cos t = 0 := by
        rw [zero, zero_mul] at re im
        have := Real.sin_sq_add_cos_sq t
        have : (1 + 2 * Real.cos t) * (Real.sin t ^ 2 + Real.cos t ^ 2) = 0 := by
          linear_combination -Real.sin t * im - Real.cos t * re
        rwa [Real.sin_sq_add_cos_sq, mul_one] at this
      have a := cos_half h1 (h2.trans h3) (by linarith)
      have b := cos_half (h1.trans h2.le) h3 (by linarith)
      rcases a with a | a <;> rcases b with b | b <;> first | exact ⟨a, b⟩ | (exfalso; linarith)
    · exfalso
      have half : t = s + π := by
        rcases lt_trichotomy (t - s) π with l | l | l
        · exact absurd opposite (Real.sin_pos_of_pos_of_lt_pi (by linarith) l).ne'
        · linarith
        · have := Real.sin_pos_of_pos_of_lt_pi (x := t - s - π) (by linarith) (by linarith)
          rw [Real.sin_sub_pi, opposite] at this
          norm_num at this
      rw [half, Real.cos_add_pi] at re im
      rw [Real.sin_add_pi] at im
      have : 2 * (Real.sin s ^ 2 + Real.cos s ^ 2) = 0 := by
        linear_combination Real.sin s * im + Real.cos s * re
      rw [Real.sin_sq_add_cos_sq] at this
      norm_num at this
  · rintro ⟨rfl, rfl⟩
    refine ⟨by positivity, by linarith, by linarith, ?_⟩
    simp only [limacon, cos_third, cos_fourth]; norm_num

lemma tangent_first : deriv limacon (2 * π / 3) = ⟨√3 / 2, -(3 / 2)⟩ := by
  have : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [deriv_eq]; beta_reduce
  rw [exp_re_im, factor, cos_third, sin_third]
  apply Complex.ext
  · simp
  · simp; linarith

lemma tangent_second : deriv limacon (4 * π / 3) = ⟨-(√3 / 2), -(3 / 2)⟩ := by
  have : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [deriv_eq]; beta_reduce
  rw [exp_re_im, factor, cos_fourth, sin_fourth]
  apply Complex.ext
  · simp
  · simp; linarith

lemma sign_value : cross (deriv limacon (4 * π / 3)) (deriv limacon (2 * π / 3)) = 3 * √3 / 2 := by
  rw [tangent_first, tangent_second, cross]; ring

lemma independent {u v : ℂ} (h : cross u v ≠ 0) : LinearIndependent ℝ ![u, v] := by
  refine LinearIndependent.pair_iff.mpr fun s t e => ?_
  have re := congrArg Complex.re e
  have im := congrArg Complex.im e
  simp at re im
  constructor
  · exact (mul_eq_zero.mp (show s * cross u v = 0 by
      unfold cross; linear_combination v.im * re - v.re * im)).resolve_right h
  · exact (mul_eq_zero.mp (show t * cross u v = 0 by
      unfold cross; linear_combination u.re * im - u.im * re)).resolve_right h

/-- The curve lies in the disc `|z| ≤ 3`, so on the left of its tangent at `γ(0) = 3`. -/
lemma left_side (t : ℝ) : 0 ≤ cross (deriv limacon 0) (limacon t - limacon 0) := by
  have d0 : deriv limacon 0 = 3 * I := by rw [deriv_eq]; simp [factor]; ring
  have v0 : limacon 0 = 3 := by simp [limacon]; norm_num
  have n : ‖limacon t‖ ≤ 3 := by
    rw [limacon, norm_mul, Complex.norm_exp_ofReal_mul_I, norm_real, mul_one, Real.norm_eq_abs,
      abs_le]
    constructor <;> linarith [Real.neg_one_le_cos t, Real.cos_le_one t]
  have := (Complex.re_le_norm _).trans n
  rw [d0, v0, cross]
  simp
  linarith

/-- A circle, run through once in one of the two directions, has the rotation index `1` or `-1`. -/
lemma round (p : ℂ) {r : ℝ} (hr : 0 < r) {n : ℤ} (hn : n ≠ 0) :
    ClosedRegular (fun t => p + r * exp (2 * π * I * n * t)) ∧
      rot (deriv fun t : ℝ => p + r * exp (2 * π * I * n * t)) 0 1 = n := by
  obtain ⟨h, e⟩ := circle_index hn
  have r0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  have d (t : ℝ) := ((h.hasDeriv t).const_mul (r : ℂ)).const_add p
  refine ⟨regular_mk d (continuous_const.mul h.cont) (fun t => by
    have := h.2.1 t
    beta_reduce at this ⊢
    rw [this]) (fun t => mul_ne_zero r0 (h.2.2 t)), ?_⟩
  rw [funext fun t => (d t).deriv, rot_const_mul zero_le_one r0 h.cont.continuousOn
    (fun t _ => h.2.2 t), e]

/-- top.intersections.eg-limacon. The derivative and its length; the rotation index `2`; the only
double point, its tangents and its sign; the position on the left of the tangent at `γ(0)`; the
formula `2 = 1 + 1`; and there is no regular homotopy to a circle. -/
theorem limacon_example :
    (∀ t : ℝ, HasDerivAt limacon (exp (t * I) * factor t) t ∧ factor t = I + 2 * I * exp (t * I) ∧
      ‖deriv limacon t‖ ^ 2 = 5 + 4 * Real.cos t ∧ 0 < 5 + 4 * Real.cos t) ∧
    ContDiff ℝ 1 limacon ∧ Function.Periodic limacon (2 * π) ∧
    rot (deriv limacon) 0 (2 * π) = 2 ∧
    doublePoints limacon (2 * π) = {(2 * π / 3, 4 * π / 3)} ∧ limacon (2 * π / 3) = 0 ∧
    deriv limacon (2 * π / 3) = ⟨√3 / 2, -(3 / 2)⟩ ∧
    deriv limacon (4 * π / 3) = ⟨-(√3 / 2), -(3 / 2)⟩ ∧
    cross (deriv limacon (4 * π / 3)) (deriv limacon (2 * π / 3)) = 3 * √3 / 2 ∧
    limacon 0 = 3 ∧ deriv limacon 0 = 3 * I ∧ (∀ t, ‖limacon t‖ ≤ 3) ∧
    (∀ t, 0 ≤ cross (deriv limacon 0) (limacon t - limacon 0)) ∧
    (∃ h : (doublePoints limacon (2 * π)).Finite,
      rot (deriv limacon) 0 (2 * π) = 1 + ∑ p ∈ h.toFinset,
        ((SignType.sign (cross (deriv limacon p.2) (deriv limacon p.1)) : ℤ) : ℝ) ∧
      ∑ p ∈ h.toFinset,
        ((SignType.sign (cross (deriv limacon p.2) (deriv limacon p.1)) : ℤ) : ℝ) = 1) ∧
    ∀ (p : ℂ) (r : ℝ) (n : ℤ), 0 < r → n = 1 ∨ n = -1 →
      ¬ RegularHomotopy (fun t => limacon (2 * π * t)) (fun t => p + r * exp (2 * π * I * n * t)) := by
  have two : (0:ℝ) < 2 * π := by positivity
  have nz (t : ℝ) : deriv limacon t ≠ 0 := by rw [deriv_eq]; exact tangent_ne t
  have pos : 0 < cross (deriv limacon (4 * π / 3)) (deriv limacon (2 * π / 3)) := by
    rw [sign_value]; positivity
  refine ⟨fun t => ⟨derivative t, factor_eq t, by rw [deriv_eq]; exact speed t,
    by linarith [Real.neg_one_le_cos t]⟩, smooth, periodic, index_two, double_points,
    by simp only [limacon, cos_third]; norm_num, tangent_first,
    tangent_second, sign_value, by simp [limacon]; norm_num, by rw [deriv_eq]; simp [factor]; ring,
    fun t => ?_, left_side, ?_, ?_⟩
  · rw [limacon, norm_mul, Complex.norm_exp_ofReal_mul_I, norm_real, mul_one, Real.norm_eq_abs,
      abs_le]
    constructor <;> linarith [Real.neg_one_le_cos t, Real.cos_le_one t]
  · obtain ⟨h, e⟩ := ((selfIntersection two smooth periodic nz).2.1 (fun s t h1 h2 h3 h4 => by
      have : (s, t) ∈ doublePoints limacon (2 * π) := ⟨h1, h2, h3, h4⟩
      rw [double_points, mem_singleton_iff, Prod.mk.injEq] at this
      rw [this.1, this.2]
      refine independent fun e => pos.ne' ?_
      unfold cross at e ⊢; linarith)).1 left_side
    have fs : h.toFinset = {(2 * π / 3, 4 * π / 3)} := by
      ext p; rw [h.mem_toFinset, double_points]; simp
    exact ⟨h, e, by rw [fs, Finset.sum_singleton, sign_pos pos]; simp⟩
  · intro p r n hr hn H
    have d (t : ℝ) : HasDerivAt (fun t => limacon (2 * π * t)) ((2 * π) • deriv limacon (2 * π * t)) t := by
      exact (HasDerivAt.scomp t (smooth.differentiable (by norm_num) _).hasDerivAt
        ((hasDerivAt_id t).const_mul (2 * π))).congr_deriv (by simp only [id, mul_one])
    have cd : Continuous (deriv limacon) := smooth.continuous_deriv (by norm_num)
    have ccd : Continuous fun t => deriv limacon (2 * π * t) := cd.comp (by fun_prop)
    have reg : ClosedRegular fun t => limacon (2 * π * t) :=
      regular_mk d (ccd.const_smul (2 * π))
        (fun t => by simp only [mul_add, mul_one, periodic (2 * π * t)])
        (fun t => smul_ne_zero two.ne' (nz _))
    obtain ⟨rc, ec⟩ := round p hr (n := n) (by rcases hn with h | h <;> simp [h])
    have := (whitneyGraustein.1 _ _ reg rc).mp H
    rw [ec, funext fun t => (d t).deriv, rot_pos (r := fun _ => 2 * π)
      (c := fun t => deriv limacon (2 * π * t)) zero_le_one (cd.comp (by fun_prop)).continuousOn
      (fun t _ => nz _) (fun _ _ => two) (fun t _ => by rw [real_smul]),
      rot_comp (φ := fun t => 2 * π * t) two.le zero_le_one cd.continuousOn (fun t _ => nz t)
        (by fun_prop) (fun t ht => ⟨mul_nonneg two.le ht.1, mul_le_of_le_one_right two.le ht.2⟩)
        (by ring) (by ring), index_two] at this
    rcases hn with h | h <;> rw [h] at this <;> norm_num at this

end Arche.Lessons.VectorFields.Limacon
