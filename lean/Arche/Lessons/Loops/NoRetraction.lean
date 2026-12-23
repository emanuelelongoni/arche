import Mathlib
import Arche.Lessons.Loops.Brouwer
noncomputable section
namespace Arche.Lessons.Loops.NoRetraction
open Degree
open scoped unitInterval

/-- top.loops.no-retraction.proof-by-degree -/
theorem byDegree (r : C(Disc,Circle)) (hr : ∀ z, r (boundary z) = z) : False := by
  let f := ContinuousMap.id Circle
  have one := compute f (a := fun s => s.val) continuous_subtypeVal (fun _ => rfl)
  have zero := (extension_iff f).mp ⟨r, hr⟩
  simp [zero] at one

/-- top.loops.no-retraction.proof-by-a-fixed-point -/
theorem byFixed (r : C(Disc,Circle)) (hr : ∀ z, r (boundary z) = z) : False := by
  let g : C(Disc,Disc) := ⟨fun z => boundary (-r z),by unfold boundary; fun_prop⟩
  obtain ⟨x,h⟩ := Brouwer.coloured g
  have e : r x = -r x := calc
    r x = r (boundary (-r x)) := congrArg r h.symm
    _ = -r x := hr _
  have E : (r x : ℂ) = -(r x : ℂ) := congrArg (fun z : Circle => (z:ℂ)) e
  have z : (r x : ℂ) = 0 := by linear_combination E / 2
  simpa [z] using Circle.norm_coe (r x)

open scoped RealInnerProductSpace
def length (x u : ℂ) : ℝ := -⟪x,u⟫ + Real.sqrt (1 - ‖x‖^2 + ⟪x,u⟫^2)

lemma hit (x u : ℂ) (hx : ‖x‖ ≤ 1) (hu : ‖u‖ = 1) :
    ‖x + length x u • u‖ = 1 := by
  have h : 0 ≤ 1 - ‖x‖^2 + ⟪x,u⟫^2 := by nlinarith [norm_nonneg x,sq_nonneg ⟪x,u⟫]
  have H : ‖x + length x u • u‖^2 = 1 := by
    rw [norm_add_sq_real,real_inner_smul_right,norm_smul,hu,mul_one,Real.norm_eq_abs,sq_abs]
    unfold length
    nlinarith [Real.sq_sqrt h]
  nlinarith [norm_nonneg (x + length x u • u)]

/-- top.loops.brouwer.proof-by-retraction -/
theorem ray (f : C(Disc,Disc)) : ∃ z, f z = z := by
  by_contra! h
  let v := fun x : Disc => x.val - (f x).val
  have nz (x) : ‖v x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr
    (fun e => h x (Subtype.ext e.symm)))
  let u := fun x => ‖v x‖⁻¹ • v x
  have unit (x) : ‖u x‖ = 1 := by
    unfold u
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
      inv_mul_cancel₀ (nz x)]
  have cv : Continuous v := by unfold v; fun_prop
  have cu : Continuous u := (cv.norm.inv₀ nz).smul cv
  let r : C(Disc,Circle) := ⟨fun x => ⟨x.val + length x.val (u x) • u x,by
    exact Metric.mem_sphere.mpr (by rw [dist_zero_right]; exact hit _ _ x.property (unit x))⟩,
    by unfold length; fun_prop⟩
  apply byDegree r
  intro z
  let x := boundary z
  have hx : ‖x.val‖ = 1 := Circle.norm_coe z
  have dot : 0 ≤ ⟪x.val,u x⟫ := by
    unfold u
    rw [real_inner_smul_right]
    apply mul_nonneg (by positivity)
    unfold v
    rw [inner_sub_right,real_inner_self_eq_norm_sq,hx]
    have H := real_inner_le_norm x.val (f x).val
    rw [hx] at H
    linarith [(f x).property]
  have L : length x.val (u x) = 0 := by
    unfold length
    rw [hx,one_pow,sub_self,zero_add,Real.sqrt_sq dot,neg_add_cancel]
  apply Subtype.ext
  change x.val + length x.val (u x) • u x = x.val
  rw [L,zero_smul,add_zero]
end Arche.Lessons.Loops.NoRetraction

