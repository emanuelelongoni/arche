import Mathlib

namespace Arche.Lessons.Astra.ClaimsGluingSpaces1.Handles

open Complex Set Topology
noncomputable section

/-- Stereographic coordinates avoiding the point -1. -/
def pt (u : ℝ) : Circle :=
  ⟨⟨(1-u^2)/(1+u^2), 2*u/(1+u^2)⟩, by
    apply (mem_sphere_zero_iff_norm (r := (1 : ℝ))).mpr
    rw [norm_def, normSq_apply]
    dsimp
    rw [show (1-u^2)/(1+u^2) * ((1-u^2)/(1+u^2)) + 2*u/(1+u^2) * (2*u/(1+u^2)) = 1
      by field_simp; ring, Real.sqrt_one]⟩

def coord (z : Circle) := (z : ℂ).im / (1 + (z : ℂ).re)

lemma coord_pt (u : ℝ) : coord (pt u) = u := by
  change 2*u/(1+u^2) / (1 + (1-u^2)/(1+u^2)) = u
  rw [show 1 + (1-u^2)/(1+u^2) = 2/(1+u^2) by field_simp; ring]
  field_simp

lemma pt_coord (z : Circle) (h : (z : ℂ) ≠ -1) : pt (coord z) = z := by
  have hs := Circle.normSq_coe z
  rw [normSq_apply] at hs
  have hn : 1 + (z : ℂ).re ≠ 0 := by
    intro e
    apply h
    apply Complex.ext
    · simp; linarith
    · simp; nlinarith [sq_nonneg (z : ℂ).im]
  apply Circle.ext
  apply Complex.ext
  · change (1-coord z^2)/(1+coord z^2) = (z : ℂ).re
    rw [div_eq_iff (by positivity)]
    unfold coord
    field_simp
    linear_combination -(1 + (z : ℂ).re) * hs
  · change 2*coord z/(1+coord z^2) = (z : ℂ).im
    rw [div_eq_iff (by positivity)]
    unfold coord
    field_simp
    linear_combination -(z : ℂ).im * hs

lemma pt_cont : Continuous pt := by
  apply Continuous.subtype_mk
  simp only [mk_eq_add_mul_I]
  fun_prop (disch := intros; positivity)

def gap (s : Circle × Circle) := ‖1 + (s.1 : ℂ) + (s.2 : ℂ)‖

def height (u v : ℝ) := (3*(1+u^2)*v - 4*u) / Real.sqrt (9*u^2+5)
def back (u t : ℝ) := (t * Real.sqrt (9*u^2+5) + 4*u) / (3*(1+u^2))

lemma height_back (u t : ℝ) : height u (back u t) = t := by
  unfold height back
  field_simp
  ring

lemma back_height (u v : ℝ) : back u (height u v) = v := by
  unfold height back
  field_simp
  ring

def chart (x : ℂ) : Circle × Circle := (pt x.re, pt (back x.re x.im))

lemma chart_cont : Continuous chart := by
  apply Continuous.prodMk
  · exact pt_cont.comp continuous_re
  · apply pt_cont.comp (f := fun x : ℂ => back x.re x.im)
    unfold back
    fun_prop (disch := intros; positivity)

lemma chart_inj : Function.Injective chart := by
  suffices Function.LeftInverse (fun s : Circle × Circle =>
      (⟨coord s.1, height (coord s.1) (coord s.2)⟩ : ℂ)) chart from this.injective
  intro x
  simp [chart, coord_pt, height_back]

lemma cover (s : Circle × Circle) (hs : 2 ≤ gap s) : ∃ x, chart x = s := by
  unfold gap at hs
  have h1 : (s.1 : ℂ) ≠ -1 := by
    intro h
    rw [h] at hs
    norm_num at hs
  have h2 : (s.2 : ℂ) ≠ -1 := by
    intro h
    rw [h, add_comm 1] at hs
    norm_num at hs
  exact ⟨⟨coord s.1, height (coord s.1) (coord s.2)⟩,
    by simp [chart, back_height, pt_coord _ h1, pt_coord _ h2]⟩

lemma gap_sq (u v : ℝ) : (gap (pt u, pt v)^2 - 4) * ((1+u^2)*(1+v^2)) =
    5+8*u*v-3*u^2-3*v^2-3*u^2*v^2 := by
  unfold gap
  rw [Complex.sq_norm, normSq_apply]
  simp only [add_re, add_im, one_re, one_im, pt]
  field_simp
  ring

lemma formula (u v : ℝ) :
    (gap (pt u, pt v)^2 - 4) * ((1+u^2)*(1+v^2)) * (3*(1+u^2)) =
    (3-(u^2+height u v ^ 2)) * (9*u^2+5) := by
  rw [gap_sq, height, div_pow, Real.sq_sqrt (by positivity)]
  field_simp
  ring

lemma position (x : ℂ) : (2 < gap (chart x) ↔ ‖x‖ < Real.sqrt 3) ∧
    (gap (chart x) = 2 ↔ ‖x‖ = Real.sqrt 3) := by
  have e := formula x.re (back x.re x.im)
  rw [height_back, show x.re ^ 2 + x.im ^ 2 = ‖x‖ ^ 2 by
    rw [Complex.sq_norm, normSq_apply]; ring, ← chart] at e
  rw [mul_assoc (gap (chart x)^2 - 4)] at e
  have hp : 0 < ((1+x.re^2)*(1+back x.re x.im^2)) * (3*(1+x.re^2)) := by positivity
  have hq : 0 < 9*x.re^2+5 := by positivity
  have gt := (mul_pos_iff_of_pos_right hp (a := gap (chart x)^2 - 4)).symm
  rw [e, mul_pos_iff_of_pos_right hq] at gt
  have eq := (mul_eq_zero_iff_right hp.ne' (a := gap (chart x)^2 - 4)).symm
  rw [e, mul_eq_zero_iff_right hq.ne'] at eq
  have g : 0 ≤ gap (chart x) := norm_nonneg _
  have p := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have q := Real.sqrt_nonneg (3:ℝ)
  constructor
  · refine Iff.trans ?_ (gt.trans ?_) <;> constructor <;> intro <;> nlinarith [norm_nonneg x]
  · refine Iff.trans ?_ (eq.trans ?_) <;> constructor <;> intro <;> nlinarith [norm_nonneg x]

abbrev Disk := Metric.closedBall (0 : ℂ) (Real.sqrt 3)

def diskMap (x : Disk) := chart x.val

theorem certificate : IsClosedEmbedding diskMap ∧
    chart '' (Metric.ball 0 (Real.sqrt 3)) = {s | 2 < gap s} ∧
    chart '' (Metric.sphere 0 (Real.sqrt 3)) = {s | gap s = 2} := by
  have c : Continuous diskMap := chart_cont.comp continuous_subtypeVal
  refine ⟨c.isClosedEmbedding (chart_inj.comp Subtype.val_injective), ?_, ?_⟩
  · ext s
    constructor
    · rintro ⟨x,h,rfl⟩
      exact (position x).1.mpr (mem_ball_zero_iff.mp h)
    · intro h
      change 2 < gap s at h
      obtain ⟨x,rfl⟩ := cover s h.le
      exact ⟨x, mem_ball_zero_iff.mpr ((position x).1.mp h), rfl⟩
  · ext s
    constructor
    · rintro ⟨x,h,rfl⟩
      exact (position x).2.mpr (mem_sphere_zero_iff_norm.mp h)
    · intro h
      change gap s = 2 at h
      obtain ⟨x,rfl⟩ := cover s h.ge
      exact ⟨x, mem_sphere_zero_iff_norm.mpr ((position x).2.mp h), rfl⟩

end
end Arche.Lessons.Astra.ClaimsGluingSpaces1.Handles
