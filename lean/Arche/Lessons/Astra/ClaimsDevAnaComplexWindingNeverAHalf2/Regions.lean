import Arche.Lessons.EntirePaths.ResiduePaths

open Set Complex Filter Metric
open scoped Real
open Arche.Lessons.EntirePaths.ResiduePaths
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaComplexWindingNeverAHalf2.Regions

def angle (t : ℝ) := (2 * t^2 - 1) * π
def circle (t : ℝ) := exp (angle t * I)

private lemma closed {a b : ℝ} (h : a ≤ b) (e : circle a = circle b) : Closed circle a b := by
  have d : ContDiff ℝ 1 circle := by
    have a : ContDiff ℝ 1 angle := by unfold angle; fun_prop
    exact ((ofRealCLM.contDiff.comp a).mul contDiff_const).cexp
  refine ⟨d.continuous.continuousOn, e, 1, fun i => if i = 0 then a else b, ?_, rfl, rfl,
    fun _ _ => d.contDiffOn⟩
  intro i j ij
  dsimp
  split_ifs <;> first | exact h | exact le_rfl | omega

private lemma unit (t : ℝ) : ‖circle t‖ = 1 := by simp [circle, norm_exp]

private lemma velocity (t : ℝ) :
    deriv circle t = circle t * (↑(4*t*π : ℝ) * I) := by
  have d : HasDerivAt angle (4*t*π) t := by
    unfold angle
    convert ((((hasDerivAt_id' t).pow 2).const_mul 2).sub_const 1).mul_const π using 1
    ring
  exact ((d.ofReal_comp.mul_const I).cexp).deriv

private lemma negative : wind circle (-1) 0 0 = -1 := by
  have eq (t : ℝ) : (circle t - 0)⁻¹ * deriv circle t = ↑(4*t*π : ℝ) * I := by
    rw [velocity, sub_zero, inv_mul_cancel_left₀ (show circle t ≠ 0 from exp_ne_zero _)]
  unfold wind along
  simp_rw [eq]
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, integral_id]
  have h : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp
  ring

private lemma back (a : ℂ) : wind circle (-1) 1 a = 0 := by
  let g := fun t => (circle t - a)⁻¹ * deriv circle t
  have odd (t : ℝ) : g (-t) = -g t := by
    simp [g, velocity, circle, angle]
  have e := intervalIntegral.integral_comp_neg (a := (-1:ℝ)) (b := 1) g
  simp only [odd, intervalIntegral.integral_neg, neg_neg] at e
  have z : (∫ t in (-1:ℝ)..1, g t) = 0 := by linear_combination -(1/2:ℂ)*e
  exact congrArg ((2*(π:ℂ)*I)⁻¹ * ·) z |>.trans (mul_zero _)

private lemma covered {z : ℂ} (hz : ‖z‖ = 1) : z ∈ trace circle (-1) 1 := by
  have c : Continuous angle := by unfold angle; fun_prop
  have bounds : arg z ∈ Icc (angle 0) (angle 1) := by
    norm_num [angle]
    exact ⟨(neg_pi_lt_arg z).le, arg_le_pi z⟩
  obtain ⟨t,ht,e⟩ := intermediate_value_Icc zero_le_one c.continuousOn bounds
  refine ⟨t, ⟨by linarith [ht.1], ht.2⟩, ?_⟩
  unfold circle
  rw [e]
  simpa [hz] using norm_mul_exp_arg_mul_I z

theorem certificate :
    (∀ (γ : ℝ → ℂ) (α β : ℝ), Closed γ α β →
      (∀ (a b : ℂ) (p : Path a b), (∀ t, p t ∉ trace γ α β) →
          wind γ α β a = wind γ α β b) ∧
      ∃ R > (0:ℝ), ∀ a : ℂ, R < ‖a‖ → wind γ α β a = 0) ∧
    (Closed circle (-1) 0 ∧ 0 ∉ trace circle (-1) 0 ∧ wind circle (-1) 0 0 = -1) ∧
    (Closed circle (-1) 1 ∧ 0 ∉ trace circle (-1) 1 ∧ 2 ∉ trace circle (-1) 1 ∧
      wind circle (-1) 1 0 = wind circle (-1) 1 2 ∧
      ∀ p : Path (0:ℂ) 2, ∃ t, p t ∈ trace circle (-1) 1) := by
  have avoid {a : ℂ} (h : ‖a‖ ≠ 1) (b : ℝ) : a ∉ trace circle (-1) b := by
    rintro ⟨t,_,rfl⟩
    exact h (unit t)
  refine ⟨?_, ⟨closed (by norm_num) ?_, avoid (by simp) _, negative⟩,
    closed (by norm_num) ?_, avoid (by simp) _, avoid (by norm_num) _,
    (back 0).trans (back 2).symm, ?_⟩
  · intro γ α β h
    constructor
    · intro a b p hp
      exact fixed h (isPreconnected_range p.continuous)
        (disjoint_left.mpr (by rintro _ ⟨t,rfl⟩; exact hp t))
        ⟨0,p.source⟩ ⟨1,p.target⟩
    obtain ⟨R,r,m⟩ := (isCompact_Icc.image_of_continuousOn h.cont).isBounded.subset_ball_lt 0 0
    refine ⟨R,r,fun a ha => outside h isOpen_ball ((convex_ball _ _).starConvex
      (mem_ball_self r)) m ?_⟩
    simpa [mem_ball] using ha.not_ge ∘ le_of_lt
  · norm_num [circle, angle, exp_neg, exp_pi_mul_I]
  · norm_num [circle, angle]
  · intro p
    obtain ⟨t,e⟩ := intermediate_value_univ (a := 0) (b := 1) p.continuous.norm
      (show (1:ℝ) ∈ Icc ‖p 0‖ ‖p 1‖ by norm_num)
    exact ⟨t, covered e⟩

end Arche.Lessons.Astra.ClaimsDevAnaComplexWindingNeverAHalf2.Regions
