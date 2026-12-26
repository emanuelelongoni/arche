import Arche.Lessons.Next.N10Roads.Closing
import Arche.Lessons.VectorFields.Limacon

set_option autoImplicit false

/-! Certificate for `geo.roads.eg-two-vertices`. -/

open Real Set
noncomputable section
namespace Arche.Lessons.Next.N10Roads.TwoVertices
open SharedB Closing
open Arche.Lessons.VectorFields.Limacon (limacon)
open Arche.Lessons.VectorFields.SelfIntersection (doublePoints)
open Arche.Lessons.VectorFields.Rotation (rot)

/-! ### The curvature in polar coordinates -/

/-- The curvature is `⟨c'', i c'⟩ / |c'|³`. -/
theorem curvature_formula {c : ℝ → ℂ} {a : ℂ} {t : ℝ} (h : HasDerivAt (deriv c) a t)
    (ne : deriv c t ≠ 0) :
    curvature c t = dot a (Complex.I * deriv c t) / ‖deriv c t‖ ^ 3 := by
  have n0 : ‖deriv c t‖ ≠ 0 := norm_ne_zero_iff.2 ne
  obtain ⟨s, hs⟩ : ∃ s, HasDerivAt (fun x => ‖deriv c x‖⁻¹) s t :=
    ⟨_, ((h.differentiableAt.norm ℝ ne).inv n0).hasDerivAt⟩
  have d : deriv (direction c) t = ‖deriv c t‖⁻¹ • a + s • deriv c t := (hs.smul h).deriv
  rw [curvature, d, direction]
  simp only [dot, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  field_simp
  ring

/-- For a curve `r(t)(cos t, sin t)` the curvature is `(r² + 2r'² - r r'') / (r² + r'²)^(3/2)`. -/
theorem polar {r r' : ℝ → ℝ} {r₂ t : ℝ} (h : ∀ x, HasDerivAt r (r' x) x)
    (h' : HasDerivAt r' r₂ t) (ne : r t ^ 2 + r' t ^ 2 ≠ 0) :
    curvature (fun x => r x • T x) t =
      (r t ^ 2 + 2 * r' t ^ 2 - r t * r₂) / (r t ^ 2 + r' t ^ 2) ^ (3 / 2 : ℝ) := by
  have d : deriv (fun x => r x • T x) = fun x => r x • N x + r' x • T x :=
    funext fun x => ((h x).smul (hasDerivAt_T x)).deriv
  have dN : HasDerivAt N (-T t) t := by
    have h := (hasDerivAt_T t).const_mul Complex.I
    rw [show N = fun θ => Complex.I * T θ from funext N_eq]
    refine h.congr_deriv ?_
    rw [N_eq, ← mul_assoc, Complex.I_mul_I, neg_one_mul]
  have d₂ := ((h t).smul dN).add (h'.smul (hasDerivAt_T t))
  have k := sin_sq_add_cos_sq t
  have sq : ‖r t • N t + r' t • T t‖ ^ 2 = r t ^ 2 + r' t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [T, N, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    linear_combination (r t ^ 2 + r' t ^ 2) * k
  have ne' : r t • N t + r' t • T t ≠ 0 := fun z => by
    rw [z, norm_zero] at sq
    exact ne (by rw [← sq]; norm_num)
  have cube : ‖r t • N t + r' t • T t‖ ^ 3 = (r t ^ 2 + r' t ^ 2) ^ (3 / 2 : ℝ) := by
    rw [← sq, ← rpow_natCast, ← rpow_natCast, ← rpow_mul (norm_nonneg _)]
    norm_num
  rw [curvature_formula (by rw [d]; exact d₂) (by rw [d]; exact ne'), d]
  simp only []
  rw [cube]
  congr 1
  simp only [dot, T, N, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
    smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.neg_re,
    Complex.neg_im]
  linear_combination (r t ^ 2 + 2 * r' t ^ 2 - r t * r₂) * k

/-! ### The example -/

theorem limacon_eq : limacon = fun t => (1 + 2 * cos t) • T t := by
  funext t
  rw [limacon, Arche.Lessons.VectorFields.Limacon.exp_re_im, Complex.real_smul]
  rfl

theorem r_deriv (t : ℝ) : HasDerivAt (fun t => 1 + 2 * cos t) (-2 * sin t) t :=
  (((hasDerivAt_cos t).const_mul 2).const_add 1).congr_deriv (by ring)

/-- `r² + r'² = 5 + 4 cos t`. -/
theorem speed_sq (t : ℝ) : (1 + 2 * cos t) ^ 2 + (-2 * sin t) ^ 2 = 5 + 4 * cos t := by
  linear_combination 4 * sin_sq_add_cos_sq t

/-- The curvature as a function of `u = cos t`. -/
def k (u : ℝ) : ℝ := (9 + 6 * u) / (5 + 4 * u) ^ (3 / 2 : ℝ)

theorem curvature_limacon (t : ℝ) : curvature limacon t = k (cos t) := by
  have p : 0 < 5 + 4 * cos t := by linarith [neg_one_le_cos t]
  rw [limacon_eq, polar r_deriv ((hasDerivAt_sin t).const_mul (-2))
    (by rw [speed_sq]; exact p.ne'), speed_sq, k]
  congr 1
  linear_combination 8 * sin_sq_add_cos_sq t

theorem k_deriv {u : ℝ} (h : 0 < 5 + 4 * u) :
    HasDerivAt k (-((24 + 12 * u) / (5 + 4 * u) ^ (5 / 2 : ℝ))) u := by
  have a : HasDerivAt (fun u : ℝ => 5 + 4 * u) 4 u := by
    simpa using ((hasDerivAt_id u).const_mul (4 : ℝ)).const_add 5
  have b : HasDerivAt (fun u : ℝ => 9 + 6 * u) 6 u := by
    simpa using ((hasDerivAt_id u).const_mul (6 : ℝ)).const_add 9
  have p := a.rpow_const (p := 3 / 2) (Or.inl h.ne')
  have q : (0 : ℝ) < (5 + 4 * u) ^ (1 / 2 : ℝ) := rpow_pos_of_pos h _
  have e₃ : (5 + 4 * u) ^ (3 / 2 : ℝ) = (5 + 4 * u) ^ (1 / 2 : ℝ) * (5 + 4 * u) := by
    rw [← rpow_add_one h.ne']; norm_num
  have e₅ : (5 + 4 * u) ^ (5 / 2 : ℝ) = (5 + 4 * u) ^ (1 / 2 : ℝ) * (5 + 4 * u) ^ 2 := by
    rw [← rpow_natCast, ← rpow_add h]; norm_num
  refine (b.div p (rpow_pos_of_pos h _).ne').congr_deriv ?_
  rw [show (3 / 2 - 1 : ℝ) = 1 / 2 by norm_num, e₃, e₅]
  field_simp
  ring

theorem k_anti : StrictAntiOn k (Icc (-1) 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun u hu => (k_deriv (by linarith [hu.1])).continuousAt.continuousWithinAt) fun u hu => ?_
  rw [interior_Icc] at hu
  have h : 0 < 5 + 4 * u := by linarith [hu.1]
  rw [(k_deriv h).deriv]
  exact neg_neg_of_pos (div_pos (by linarith [hu.1]) (rpow_pos_of_pos h _))

/-- The angle of the direction: `γ'(t) = i e^{2it} (2 + e^{-it})`. -/
def angle (t : ℝ) : ℝ := π / 2 + 2 * t + Complex.arg (2 + Complex.exp (-(t * Complex.I)))

theorem T_exp (θ : ℝ) : T θ = Complex.exp (θ * Complex.I) := by
  rw [Complex.exp_mul_I, T_eq, Complex.ofReal_cos, Complex.ofReal_sin]

theorem second_re (t : ℝ) : 0 < (2 + Complex.exp (-(t * Complex.I))).re := by
  have : (Complex.exp (-(t * Complex.I))).re = cos t := by
    rw [show -((t : ℂ) * Complex.I) = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re, cos_neg]
  rw [Complex.add_re, this]
  norm_num
  linarith [neg_one_le_cos t]

theorem angle_continuous : Continuous angle := by
  unfold angle
  refine (by fun_prop : Continuous fun t : ℝ => π / 2 + 2 * t).add ?_
  exact continuous_iff_continuousAt.2 fun t =>
    ((Complex.continuousAt_arg (Or.inl (second_re t))).comp
      (f := fun t : ℝ => 2 + Complex.exp (-(t * Complex.I)))
      (by fun_prop : Continuous fun t : ℝ => 2 + Complex.exp (-(t * Complex.I))).continuousAt)

theorem limacon_deriv (t : ℝ) : deriv limacon t =
    ‖2 + Complex.exp (-(t * Complex.I))‖ • T (angle t) := by
  rw [Arche.Lessons.VectorFields.Limacon.deriv_eq]
  simp only []
  rw [Arche.Lessons.VectorFields.Limacon.factor_eq, Complex.real_smul, T_exp, angle]
  push_cast
  rw [add_mul, Complex.exp_add, mul_left_comm, Complex.norm_mul_exp_arg_mul_I, add_mul,
    Complex.exp_add, Complex.exp_pi_div_two_mul_I,
    show (2 * (t : ℂ)) * Complex.I = t * Complex.I + t * Complex.I by ring, Complex.exp_add]
  have : Complex.exp (t * Complex.I) * Complex.exp (-(t * Complex.I)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  linear_combination (-Complex.I * Complex.exp (t * Complex.I)) * this

theorem second_norm (t : ℝ) : 0 < ‖2 + Complex.exp (-(t * Complex.I))‖ :=
  norm_pos_iff.2 fun z => by have := second_re t; rw [z] at this; simp at this

theorem direction_limacon (t : ℝ) : direction limacon t = T (angle t) := by
  rw [direction, limacon_deriv, norm_smul, norm_T, mul_one, norm_norm, smul_smul,
    inv_mul_cancel₀ (second_norm t).ne', one_smul]

theorem angle_round (t : ℝ) : angle (t + 2 * π) = angle t + 4 * π := by
  have : Complex.exp (-(((t + 2 * π : ℝ) : ℂ) * Complex.I)) = Complex.exp (-(t * Complex.I)) := by
    rw [show -(((t + 2 * π : ℝ) : ℂ) * Complex.I) = -(t * Complex.I) - 2 * π * Complex.I by
      push_cast; ring, Complex.exp_periodic.sub_eq]
  rw [angle, angle, this]
  ring

theorem curvature_pos (t : ℝ) : 0 < curvature limacon t := by
  rw [curvature_limacon, k]
  have := neg_one_le_cos t
  exact div_pos (by linarith) (rpow_pos_of_pos (by linarith) _)

theorem angle_mono : StrictMono angle := by
  have dd : Differentiable ℝ (direction limacon) := fun t => by
    have h : ContDiff ℝ 1 (deriv limacon) := by
      rw [Arche.Lessons.VectorFields.Limacon.deriv_eq]
      unfold Arche.Lessons.VectorFields.Limacon.factor
      have a : ContDiff ℝ 1 fun t : ℝ => ((-2 * sin t : ℝ) : ℂ) :=
        Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_sin)
      have b : ContDiff ℝ 1 fun t : ℝ => ((1 + 2 * cos t : ℝ) : ℂ) :=
        Complex.ofRealCLM.contDiff.comp
          (contDiff_const.add (contDiff_const.mul contDiff_cos))
      have e : ContDiff ℝ 1 fun t : ℝ => Complex.exp (t * Complex.I) :=
        (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp
      exact e.mul (a.add (contDiff_const.mul b))
    have d := h.differentiable one_ne_zero t
    have ne : deriv limacon t ≠ 0 := norm_ne_zero_iff.1 (by
      rw [limacon_deriv, norm_smul, norm_T, mul_one, norm_norm]; exact (second_norm t).ne')
    exact ((d.norm ℝ ne).inv (norm_ne_zero_iff.2 ne)).smul d
  have da := angle_differentiable dd angle_continuous direction_limacon
  refine strictMono_of_deriv_pos fun t => ?_
  have h := curvature_eq direction_limacon (da t).hasDerivAt
  have p := curvature_pos t
  rw [h] at p
  exact (div_pos_iff_of_pos_right (by
    rw [limacon_deriv, norm_smul, norm_T, mul_one, norm_norm]; exact second_norm t)).1 p

/-- `geo.roads.eg-two-vertices`. The curve `γ(t) = (1 + 2 cos t)(cos t, sin t)`: it is closed, has
the total turn `4π` and one crossing; the formula for the curvature in polar coordinates; the
curvature of `γ` and its derivative as a function of `u = cos t`; it rises from `5/9` at `0` to `3`
at `π` and falls again, and its derivative is `0` in exactly two points of the curve. The angle of
the direction can be taken as the parameter, and one period of `γ` is then `4π` long. -/
theorem two_vertices :
    ((∀ t, limacon t = (1 + 2 * cos t) • T t) ∧ Function.Periodic limacon (2 * π) ∧
      rot (deriv limacon) 0 (2 * π) = 2 ∧
      doublePoints limacon (2 * π) = {(2 * π / 3, 4 * π / 3)}) ∧
    (∀ (r r' : ℝ → ℝ) (r₂ t : ℝ), (∀ x, HasDerivAt r (r' x) x) → HasDerivAt r' r₂ t →
      r t ^ 2 + r' t ^ 2 ≠ 0 → curvature (fun x => r x • T x) t =
        (r t ^ 2 + 2 * r' t ^ 2 - r t * r₂) / (r t ^ 2 + r' t ^ 2) ^ (3 / 2 : ℝ)) ∧
    (∀ t, HasDerivAt (fun t => 1 + 2 * cos t) (-2 * sin t) t ∧
      (1 + 2 * cos t) ^ 2 + (-2 * sin t) ^ 2 = 5 + 4 * cos t ∧
      curvature limacon t = (9 + 6 * cos t) / (5 + 4 * cos t) ^ (3 / 2 : ℝ) ∧
      0 < curvature limacon t) ∧
    (∀ u ∈ Icc (-1 : ℝ) 1,
      HasDerivAt (fun u : ℝ => (9 + 6 * u) / (5 + 4 * u) ^ (3 / 2 : ℝ))
        (-((24 + 12 * u) / (5 + 4 * u) ^ (5 / 2 : ℝ))) u ∧
      -((24 + 12 * u) / (5 + 4 * u) ^ (5 / 2 : ℝ)) < 0) ∧
    (curvature limacon 0 = 5 / 9 ∧ curvature limacon π = 3 ∧
      StrictMonoOn (curvature limacon) (Icc 0 π) ∧
      StrictAntiOn (curvature limacon) (Icc π (2 * π)) ∧
      {t ∈ Ico 0 (2 * π) | deriv (curvature limacon) t = 0} = {0, π} ∧
      limacon 0 ≠ limacon π) ∧
    ∃ φ : ℝ → ℝ, Continuous φ ∧ StrictMono φ ∧ (∀ t, direction limacon t = T (φ t)) ∧
      ∀ t, φ (t + 2 * π) = φ t + 4 * π := by
  have hκ : curvature limacon = fun t => k (cos t) := funext curvature_limacon
  have five (u : ℝ) (hu : -1 ≤ u) : 0 < 5 + 4 * u := by linarith
  have neg (u : ℝ) (hu : -1 ≤ u) : -((24 + 12 * u) / (5 + 4 * u) ^ (5 / 2 : ℝ)) < 0 :=
    neg_neg_of_pos (div_pos (by linarith) (rpow_pos_of_pos (five u hu) _))
  have cm (t : ℝ) : cos t ∈ Icc (-1 : ℝ) 1 := ⟨neg_one_le_cos t, cos_le_one t⟩
  refine ⟨⟨fun t => congrFun limacon_eq t, Arche.Lessons.VectorFields.Limacon.periodic,
      Arche.Lessons.VectorFields.Limacon.index_two,
      Arche.Lessons.VectorFields.Limacon.double_points⟩,
    fun _ _ _ _ h h' ne => polar h h' ne,
    fun t => ⟨r_deriv t, speed_sq t, curvature_limacon t, curvature_pos t⟩,
    fun u hu => ⟨k_deriv (five u hu.1), neg u hu.1⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
    angle, angle_continuous, angle_mono, direction_limacon, angle_round⟩
  · rw [curvature_limacon, cos_zero, k]
    have : (5 + 4 * 1 : ℝ) ^ (3 / 2 : ℝ) = 27 := by
      rw [show (5 + 4 * 1 : ℝ) = 3 ^ (2 : ℝ) by norm_num, ← rpow_mul (by norm_num)]
      norm_num
    rw [this]
    norm_num
  · rw [curvature_limacon, cos_pi, k]
    norm_num
  · rw [hκ]
    exact fun x hx y hy l => k_anti (cm y) (cm x) (strictAntiOn_cos hx hy l)
  · rw [hκ]
    intro x hx y hy l
    refine k_anti (cm x) (cm y) ?_
    rw [← cos_two_pi_sub x, ← cos_two_pi_sub y]
    exact strictAntiOn_cos ⟨by linarith [hy.2], by linarith [hy.1]⟩
      ⟨by linarith [hx.2], by linarith [hx.1]⟩ (by linarith)
  · ext t
    have d : deriv (curvature limacon) t =
        -((24 + 12 * cos t) / (5 + 4 * cos t) ^ (5 / 2 : ℝ)) * -sin t := by
      rw [hκ]
      exact ((k_deriv (five _ (cm t).1)).comp t (hasDerivAt_cos t)).deriv
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    rw [d, mul_eq_zero, or_iff_right (neg _ (cm t).1).ne, neg_eq_zero]
    constructor
    · rintro ⟨h, s⟩
      rcases lt_trichotomy t π with l | l | l
      · rcases h.1.eq_or_lt with z | z
        · exact Or.inl z.symm
        · exact absurd s (sin_pos_of_pos_of_lt_pi z l).ne'
      · exact Or.inr l
      · refine absurd s (ne_of_lt ?_)
        rw [← sin_sub_two_pi]
        exact sin_neg_of_neg_of_neg_pi_lt (by linarith [h.2]) (by linarith)
    · have := pi_pos
      rintro (rfl | rfl)
      · exact ⟨⟨le_rfl, by linarith⟩, sin_zero⟩
      · exact ⟨⟨this.le, by linarith⟩, sin_pi⟩
  · rw [limacon_eq]
    intro e
    have := congrArg Complex.re e
    norm_num [T] at this

end Arche.Lessons.Next.N10Roads.TwoVertices
