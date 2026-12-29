import Arche.Lessons.Astra.AnaSpreadHeatWave1.SpaceDefs
open MeasureTheory Metric Set Filter Topology
open Arche.Lessons.Pde.MeanValue
noncomputable section
namespace Arche.Lessons.Astra.AnaSpreadHeatWave1.SpaceMean

open SpaceDefs

lemma area_pos : 0 < (σ 3).real univ := by
  rw [σ,Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin]
  exact mul_pos (by positivity) (ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne)

@[simp] lemma m_zero (h : E 3 → ℝ) (x : E 3) : m h x 0 = h x := by
  simp only [m,zero_smul,add_zero,integral_const,smul_eq_mul]
  exact mul_div_cancel_left₀ _ area_pos.ne'

def A (h : E 3 → ℝ) (x : E 3) := surface (fun y => h (x+y))
def J (h : E 3 → ℝ) (x : E 3) (r : ℝ) := ∫ y in ball (0 : E 3) r, h (x+y)
def Q (h : E 3 → ℝ) (x : E 3) (r : ℝ) := ∫ y in ball (0 : E 3) r, ‖y‖^2 * h (x+y)
def U (h : E 3 → ℝ) (x : E 3) (r : ℝ) := ∫ y in B 3, h (x+r • y)

variable {h : E 3 → ℝ} {r : ℝ}

lemma cont_lap (c : ContDiff ℝ 2 h) : Continuous (lap h) := by
  unfold lap
  apply continuous_finsetSum
  intro i _
  exact ((smoothD c i).continuous_fderiv one_ne_zero).clm_apply continuous_const

lemma dJ (c : Continuous h) (x : E 3) (hr : 0 < r) :
    HasDerivAt (J h x) (r^2 * A h x r) r :=
  polarDerivative (fun y => h (x+y)) (by fun_prop) hr

lemma dQ (c : Continuous h) (x : E 3) (hr : 0 < r) :
    HasDerivAt (Q h x) (r^4 * A h x r) r := by
  have d := polarDerivative (fun y : E 3 => ‖y‖^2 * h (x+y)) (by fun_prop) hr
  have e : surface (fun y : E 3 => ‖y‖^2 * h (x+y)) r = r^2 * A h x r := by
    unfold A surface
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun θ => ?_)
    simp [norm_smul,abs_of_pos hr,S]
  rw [e,show r^(3-1:ℕ)*(r^2*A h x r) = r^4*A h x r by ring] at d
  exact d

lemma scale (x : E 3) (hr : 0 < r) : J h x r = r^3 * U h x r := by
  simpa [J,U] using fixedScale (fun y => h (x+y)) (0:E 3) hr

lemma scaleQ (x : E 3) (hr : 0 < r) :
    Q h x r = r^5 * ∫ y in B 3, ‖y‖^2 * h (x+r • y) := by
  unfold Q
  rw [fixedScale (fun y => ‖y‖^2 * h (x+y)) (0:E 3) hr]
  simp only [zero_add,norm_smul,Real.norm_eq_abs,abs_of_pos hr,mul_pow,mul_assoc]
  rw [integral_const_mul]
  ring

def V (h : E 3 → ℝ) (x : E 3) (r : ℝ) :=
  (r^2 * J (lap h) x r - Q (lap h) x r) / (2*r^4)

lemma dU (c : ContDiff ℝ 2 h) (x : E 3) (hr : 0 < r) : HasDerivAt (U h x) (V h x r) r := by
  have a := cont_lap c
  let l := fun y : E 3 => lap h (x+r • y)
  have ci : Continuous l := by unfold l; fun_prop
  have e : (∫ y in B 3, r * lap h (x+r • y) * w y) =
      r/2 * ((∫ y in B 3, l y) - ∫ y in B 3, ‖y‖^2 * l y) := by
    rw [← integral_sub (intB ci) (intB (by fun_prop)),← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_ball
    intro y hy
    have h1 : ‖y‖ ≤ 1 := by simpa [B] using (mem_ball.mp hy).le
    simp only [l,w,min_eq_left h1]
    ring
  have ev : V h x r = r/2 * ((∫ y in B 3, l y) - ∫ y in B 3, ‖y‖^2 * l y) := by
    rw [V,scale x hr,scaleQ x hr]
    unfold l U
    field_simp
  rw [ev,← e]
  exact weighted c x r

lemma A_eq (c : ContDiff ℝ 2 h) (x : E 3) (hr : 0 < r) :
    A h x r = 3 * U h x r + r * V h x r := by
  have d := ((hasDerivAt_id' r).pow 3).mul (dU c x hr)
  have e := (dJ c.continuous x hr).unique
    (d.congr_of_eventuallyEq (Eventually.mono (Ioi_mem_nhds hr) (fun s hs => scale x hs)))
  apply mul_left_cancel₀ (pow_ne_zero 2 hr.ne')
  rw [e,Pi.pow_apply]; ring

lemma dA (c : ContDiff ℝ 2 h) (x : E 3) (hr : 0 < r) :
    HasDerivAt (A h x) (J (lap h) x r / r^2) r := by
  have a := cont_lap c
  have dr := hasDerivAt_id' r
  have dv := ((((dr.pow 2).mul (dJ a x hr)).sub (dQ a x hr)).div
    ((dr.pow 4).const_mul 2) (show 2*r^4 ≠ 0 by positivity))
  have d := ((dU c x hr).const_mul 3).add (dr.mul dv)
  have e : A h x =ᶠ[𝓝 r] fun s => 3 * U h x s + s * V h x s :=
    Eventually.mono (Ioi_mem_nhds hr) (fun s hs => A_eq c x hs)
  apply HasDerivAt.congr_of_eventuallyEq _ e
  convert d using 1
  · rfl
  simp only [Pi.pow_apply,Pi.mul_apply,Pi.div_apply,Pi.sub_apply]
  unfold V
  field_simp; ring

lemma dM (c : ContDiff ℝ 2 h) (x : E 3) (hr : 0 < r) :
    HasDerivAt (fun s => s * m h x s)
      ((A h x r + J (lap h) x r / r) / (σ 3).real univ) r := by
  have d := (hasDerivAt_id' r).mul ((dA c x hr).div_const ((σ 3).real univ))
  change HasDerivAt (fun s => s * (A h x s / (σ 3).real univ)) _ _
  convert d using 1
  rw [show r * (J (lap h) x r / r^2 / (σ 3).real univ) =
      (J (lap h) x r / r) / (σ 3).real univ by rw [← mul_div_assoc]; congr 1; field_simp]
  ring

theorem step1 (c : ContDiff ℝ 2 h) (x : E 3) (hr : 0 < r) :
    HasDerivAt (deriv (fun s => s * m h x s)) (r * m (lap h) x r) r := by
  have d := ((dA c x hr).add ((dJ (cont_lap c) x hr).div (hasDerivAt_id' r) hr.ne')).div_const
    ((σ 3).real univ)
  have e : deriv (fun s => s * m h x s) =ᶠ[𝓝 r]
      fun s => (A h x s + J (lap h) x s / s) / (σ 3).real univ :=
    Eventually.mono (Ioi_mem_nhds hr) (fun s hs => (dM c x hs).deriv)
  apply HasDerivAt.congr_of_eventuallyEq _ e
  convert d using 1
  change r * (A (lap h) x r / (σ 3).real univ) = _
  rw [← mul_div_assoc]
  congr 1
  field_simp
  ring

end Arche.Lessons.Astra.AnaSpreadHeatWave1.SpaceMean
