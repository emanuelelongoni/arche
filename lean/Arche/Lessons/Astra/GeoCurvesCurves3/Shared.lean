import Mathlib
import Arche.Lessons.SecondProofs.Curves

/-! Both paths are images of the unit circle by odd order isomorphisms on the two coordinates. Define inside and outside using the actual connected components of the complement. -/

noncomputable section
namespace Arche.Lessons.Astra.GeoCurvesCurves3.Shared

open Set Metric Filter Topology
open scoped unitInterval
open Real Function MeasureTheory Bornology Arche.Lessons.SecondProofs.Curves
open scoped Classical
set_option maxHeartbeats 650000
set_option linter.unusedSectionVars false

abbrev PathFn := ℝ → ℂ
def trace (c : PathFn) := c '' Icc 0 (2*π)
def Simple (c : PathFn) := ContDiff ℝ 1 c ∧ c 0 = c (2*π) ∧ InjOn c (Ico 0 (2*π))
def Left (c : PathFn) (U V : Set ℂ) :=
  ∀ t : ℝ, deriv c t ≠ 0 → ∀ᶠ h : ℝ in 𝓝[>] 0,
    c t + Complex.I * h * deriv c t ∈ U ∧ c t - Complex.I * h * deriv c t ∈ V
def integral (c : PathFn) := ∫ t in (0:ℝ)..(2*π), (c t).re * (deriv c t).im
def Answer (c : PathFn) (a : ℝ) :=
  Simple c ∧ integral c = a ∧ 0 < a ∧
  ∃ U V : Set ℂ, components (trace c)ᶜ = {U,V} ∧ IsBounded U ∧ ¬ IsBounded V ∧
    U ∈ components (trace c)ᶜ ∧ V ∈ components (trace c)ᶜ ∧
    volume U = ENNReal.ofReal a ∧ Left c U V

def starPath (t : ℝ) : ℂ := ⟨cos t ^ 3,sin t ^ 3⟩
def ellipse (a b t : ℝ) : ℂ := ⟨a * cos t,b * sin t⟩

structure Axis where
  e : ℝ ≃o ℝ
  neg : ∀ t, e (-t) = -e t

namespace Axis
variable (F : Axis)
lemma zero : F.e 0 = 0 := by
  have h := F.neg 0
  rw [neg_zero] at h
  linarith

def scale (a : ℝ) (h : 0 < a) : Axis :=
  ⟨StrictMono.orderIsoOfSurjective (fun t => a*t)
    (fun _ _ lt => mul_lt_mul_of_pos_left lt h)
    (fun t => ⟨t/a,mul_div_cancel₀ _ h.ne'⟩),fun _ => mul_neg _ _⟩

lemma onto : Surjective (fun x : ℝ => x^3) := by
  intro y
  let r := |y|+1
  have hr : 1 ≤ r := by unfold r; linarith [abs_nonneg y]
  have e : r ≤ r^3 := by
    have u : 0 ≤ r := by linarith
    have a : 0 ≤ r^2 - 1 := by nlinarith
    nlinarith [mul_nonneg u a]
  have l : (-r)^3 ≤ y := by rw [(by decide : Odd 3).neg_pow]; unfold r at *; linarith [neg_abs_le y]
  have u : y ≤ r^3 := by unfold r at *; linarith [le_abs_self y]
  obtain ⟨x,_,eq⟩ := intermediate_value_Icc (f := fun x : ℝ => x^3)
    (show -r ≤ r by linarith) (by fun_prop) ⟨l,u⟩
  exact ⟨x,eq⟩

def cube : Axis :=
  ⟨StrictMono.orderIsoOfSurjective _ (Odd.strictMono_pow (by decide : Odd 3)) onto,
    fun x => by change (-x)^3 = -(x^3); ring⟩

end Axis

variable (F G : Axis)
def H : ℂ ≃ₜ ℂ :=
  Complex.equivRealProdCLM.toHomeomorph.trans
    ((F.e.toHomeomorph.prodCongr G.e.toHomeomorph).trans Complex.equivRealProdCLM.symm.toHomeomorph)

def circle (t : ℝ) : ℂ := ⟨cos t,sin t⟩
def path : PathFn := H F G ∘ circle
lemma coe (t) : (Circle.exp t : ℂ) = circle t := by
  rw [Circle.coe_exp]
  exact Complex.ext (Complex.exp_ofReal_mul_I_re t) (Complex.exp_ofReal_mul_I_im t)

lemma norm_circle (t) : ‖circle t‖ = 1 := by rw [← coe,Circle.norm_coe]

lemma closed : path F G 0 = path F G (2*π) := by
  simp [path,circle]
lemma inj : InjOn (path F G) (Ico 0 (2*π)) := by
  intro s hs t ht e
  apply Circle.exp_injOn_Ico (by linarith) hs ht
  apply Subtype.ext
  rw [coe,coe]
  exact (H F G).injective e

def radius (z : ℂ) := ‖(H F G).symm z‖
def inner := {z | radius F G z < 1}
def outer := {z | 1 < radius F G z}

lemma boundary : trace (path F G) = {z | radius F G z = 1} := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨t,_,rfl⟩
    change ‖(H F G).symm (H F G (circle t))‖ = 1
    rw [Homeomorph.symm_apply_apply,norm_circle]
  intro z hz
  let v := (H F G).symm z
  have h : ‖v‖ = 1 := hz
  have e : circle v.arg = v := by
    have m := Complex.norm_mul_exp_arg_mul_I v
    rw [h,Complex.ofReal_one,one_mul] at m
    rw [← coe,Circle.coe_exp]; exact m
  have per : Periodic circle (2*π) := fun t => by simp [circle,sin_add_two_pi,cos_add_two_pi]
  obtain ⟨t,ht,eq⟩ := per.exists_mem_Ico (by positivity) v.arg 0
  rw [zero_add] at ht
  exact ⟨t,Ico_subset_Icc_self ht,by rw [path,comp_apply,← eq,e]; exact (H F G).apply_symm_apply z⟩

lemma radius_sq (z) :
    radius F G z ^ 2 = F.e.symm z.re ^ 2 + G.e.symm z.im ^ 2 := by
  have e := Complex.sq_norm_sub_sq_re ((H F G).symm z)
  exact (sub_eq_iff_eq_add'.mp e)

end Arche.Lessons.Astra.GeoCurvesCurves3.Shared
