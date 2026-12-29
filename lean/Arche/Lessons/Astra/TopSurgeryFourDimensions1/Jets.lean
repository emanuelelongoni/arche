import Arche.Lessons.Astra.TopSurgeryFourDimensions1.Shared
import Arche.Lessons.Astra.TopSurgeryFourDimensions1.Avoid

namespace Arche.Lessons.Astra.TopSurgeryFourDimensions1.Jets
noncomputable section

open Set Metric Filter Function MeasureTheory Module
open scoped Manifold ContDiff Topology
open Arche.Lessons.Manifolds

open Arche.Lessons.Astra.TopSurgeryFourDimensions1 Arche.Lessons.Astra.TopSurgeryFourDimensions1.Shared

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Z (V : Type*) := V × ℝ × ℝ
abbrev Pair (V : Type*) := (ℝ × ℝ × ℝ) × Param V
abbrev Single (V : Type*) := (ℝ × ℝ) × Param V

def arg (p : Param V) (a t : ℝ) : Z V := (gate t • atAngle p a, a,t)
def tangent (p : Param V) (a t : ℝ) : Z V := (gate t • speed p a,1,0)

def diff (f : Z V → E) (w : Pair V) : E :=
  f (arg w.2 w.1.1 w.1.2.2) - f (arg w.2 w.1.2.1 w.1.2.2)
def velocity (f : Z V → E) (w : Single V) : E :=
  fderiv ℝ f (arg w.2 w.1.1 w.1.2) (tangent w.2 w.1.1 w.1.2)

/-- The differential is onto in the motion variables alone. -/
def onto (f : Z V → E) (z : Z V) := ∀ v, ∃ x, fderiv ℝ f z (x,0,0) = v

lemma smooth_arg : ContDiff ℝ ∞ (fun w : Single V => arg w.2 w.1.1 w.1.2) := by
  have g := gate_smooth
  unfold arg atAngle
  fun_prop

lemma smooth_tangent : ContDiff ℝ ∞ (fun w : Single V => tangent w.2 w.1.1 w.1.2) := by
  have g := gate_smooth
  unfold tangent speed
  fun_prop

lemma first_arg : ContDiff ℝ ∞ (fun w : Pair V => arg w.2 w.1.1 w.1.2.2) :=
  by
    have g := gate_smooth
    unfold arg atAngle
    fun_prop
lemma second_arg : ContDiff ℝ ∞ (fun w : Pair V => arg w.2 w.1.2.1 w.1.2.2) :=
  by
    have g := gate_smooth
    unfold arg atAngle
    fun_prop

variable {f : Z V → E} {a b t : ℝ} {p : Param V}

lemma vel_smooth {w : Single V} (h : ContDiffAt ℝ ∞ f (arg w.2 w.1.1 w.1.2)) :
    ContDiffAt ℝ ∞ (velocity f) w :=
  ((h.fderiv_right (m := ∞) (by simp)).comp w smooth_arg.contDiffAt).clm_apply
    smooth_tangent.contDiffAt

lemma diff_smooth {w : Pair V} (a : ContDiffAt ℝ ∞ f (arg w.2 w.1.1 w.1.2.2))
    (b : ContDiffAt ℝ ∞ f (arg w.2 w.1.2.1 w.1.2.2)) : ContDiffAt ℝ ∞ (diff f) w :=
  (a.comp w first_arg.contDiffAt).sub (b.comp w second_arg.contDiffAt)

lemma along_angle (p : Param V) (a t : ℝ) :
    HasDerivAt (fun s => arg p s t) (tangent p a t) a :=
  ((angle_deriv p a).const_smul (gate t)).prodMk
    ((hasDerivAt_id' a).prodMk (hasDerivAt_const _ _))

lemma along_param (p q : Param V) (a t : ℝ) :
    HasDerivAt (fun r : ℝ => arg (p+r • q) a t) (gate t • atAngle q a,0,0) 0 := by
  have h : HasDerivAt (fun r : ℝ => atAngle (p+r • q) a) (atAngle q a) 0 := by
    simp_rw [at_line]
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const (atAngle q a)).const_add (atAngle p a))
  exact (h.const_smul (gate t)).prodMk
    ((hasDerivAt_const _ _).prodMk (hasDerivAt_const _ _))

lemma read_velocity (h : ContDiffAt ℝ ∞ f (arg p a t)) :
    deriv (fun s => f (arg p s t)) a = velocity f ((a,t),p) :=
  ((h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt a (along_angle p a t)).deriv

theorem pair_surj (h1 : ContDiffAt ℝ ∞ f (arg p a t)) (h2 : ContDiffAt ℝ ∞ f (arg p b t))
    (s : onto f (arg p a t)) (ne : Circle.exp a ≠ Circle.exp b) (gt : gate t ≠ 0) :
    Surjective (fderiv ℝ (diff f) ((a,b,t),p)) := by
  refine Avoid.via_lines ((diff_smooth (w := ((a,b,t),p)) h1 h2).differentiableAt (by simp))
    fun v => ?_
  obtain ⟨x,hx⟩ := s v
  obtain ⟨q,u,w⟩ := two_points ne ((gate t)⁻¹ • x) 0
  have der (r : ℝ) (hr : ContDiffAt ℝ ∞ f (arg p r t)) :
      HasDerivAt (fun l : ℝ => f (arg (p + l • q) r t))
        (fderiv ℝ f (arg p r t) (gate t • atAngle q r,0,0)) 0 := by
    have d : DifferentiableAt ℝ f (arg (p + (0:ℝ) • q) r t) := by
      simpa using hr.differentiableAt (by simp)
    simpa only [zero_smul,add_zero,Function.comp_def] using
      d.hasFDerivAt.comp_hasDerivAt (0:ℝ) (along_param p q r t)
  have both := (der a h1).sub (der b h2)
  rw [u,w,smul_inv_smul₀ gt,smul_zero,hx,show ((0:V),(0:ℝ),(0:ℝ)) = (0:Z V) from rfl,
    map_zero,sub_zero] at both
  exact ⟨q,both⟩

theorem vel_surj (h : ContDiffAt ℝ ∞ f (arg p a t))
    (s : onto f (arg p a t)) (gt : gate t ≠ 0) :
    Surjective (fderiv ℝ (velocity f) ((a,t),p)) := by
  refine Avoid.via_lines ((vel_smooth (w := ((a,t),p)) h).differentiableAt (by simp))
    fun v => ?_
  obtain ⟨x,hx⟩ := s v
  obtain ⟨q,u,w⟩ := fix_value a ((gate t)⁻¹ • x)
  refine ⟨q,?_⟩
  have e (r : ℝ) : velocity f ((a,t),p + r • q) = velocity f ((a,t),p) + r • v := by
    have point : arg (p+r • q) a t = arg p a t := by simp [arg,at_line,u]
    have vec : tangent (p+r • q) a t = tangent p a t + r • (x,(0:ℝ),(0:ℝ)) := by
      simp only [tangent,speed_line,w,smul_add,smul_comm (gate t) r _,smul_inv_smul₀ gt]
      simp
    change fderiv ℝ f _ (tangent (p+r • q) a t) = _
    rw [point,vec,map_add,map_smul,hx]
    rfl
  change HasDerivAt (fun r : ℝ => velocity f ((a,t),p+r • q)) v 0
  simp_rw [e]
  simpa using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add (velocity f ((a,t),p)))

end
end Arche.Lessons.Astra.TopSurgeryFourDimensions1.Jets
