import Mathlib

open MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Arche.Lessons.Astra.ClaimsDevAnaPiecesQuestionTooStiff2.Finger

set_option autoImplicit false

/-- Absolutely continuous representatives of the fixed-end energy space. -/
def Fixed (u : ℝ → ℝ) : Prop :=
  AbsolutelyContinuousOnInterval u 0 1 ∧ u 0 = 0 ∧ u 1 = 0 ∧
  IntervalIntegrable (fun x => deriv u x * deriv u x) volume 0 1

def Represents (z : ℝ → ℝ) (t : ℝ) : Prop :=
  Fixed z ∧ ∀ u, Fixed u → (∫ x in (0:ℝ)..1, deriv u x * deriv z x) = u t

def tent (t x : ℝ) := min x t - t * x

lemma left {x t : ℝ} (h : x < t) : HasDerivAt (tent t) (1-t) x := by
  have hd : HasDerivAt (fun y : ℝ => y - t*y) (1-t) x := by
    simpa [Pi.sub_def] using (hasDerivAt_id' x).sub ((hasDerivAt_id' x).const_mul t)
  apply hd.congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds h] with y hy
  exact congrArg (· - t*y) (min_eq_left (le_of_lt hy))

lemma right {x t : ℝ} (h : t < x) : HasDerivAt (tent t) (-t) x := by
  have hd : HasDerivAt (fun y : ℝ => t - t*y) (-t) x := by
    simpa using ((hasDerivAt_id' x).const_mul t).const_sub t
  apply hd.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds h] with y hy
  exact congrArg (· - t*y) (min_eq_right (le_of_lt hy))

lemma split {u : ℝ → ℝ} {t : ℝ} (hu : AbsolutelyContinuousOnInterval u 0 1)
    (ht : t ∈ Icc (0:ℝ) 1) :
    IntervalIntegrable (fun x => deriv u x * deriv (tent t) x) volume 0 1 ∧
    (∫ x in (0:ℝ)..1, deriv u x * deriv (tent t) x) =
      (u t - u 0)*(1-t) + (u 1 - u t)*(-t) := by
  have hL : AbsolutelyContinuousOnInterval u 0 t :=
    hu.mono (by rw [uIcc_of_le ht.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc le_rfl ht.2)
  have hR : AbsolutelyContinuousOnInterval u t 1 :=
    hu.mono (by rw [uIcc_of_le ht.2, uIcc_of_le zero_le_one]; exact Icc_subset_Icc ht.1 le_rfl)
  let p := fun x => deriv u x * deriv (tent t) x
  have el : EqOn p (fun x => deriv u x * (1-t)) (uIoo 0 t) := by
    rw [uIoo_of_le ht.1]
    intro x hx
    exact congrArg (deriv u x * ·) (left hx.2).deriv
  have er : EqOn p (fun x => deriv u x * (-t)) (uIoo t 1) := by
    rw [uIoo_of_le ht.2]
    intro x hx
    exact congrArg (deriv u x * ·) (right hx.1).deriv
  have il := (hL.intervalIntegrable_deriv.mul_const (1-t)).congr_uIoo el.symm
  have ir := (hR.intervalIntegrable_deriv.mul_const (-t)).congr_uIoo er.symm
  refine ⟨il.trans ir, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals il ir,
    intervalIntegral.integral_congr_uIoo el, intervalIntegral.integral_congr_uIoo er,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
    hL.integral_deriv_eq_sub, hR.integral_deriv_eq_sub]

lemma represents {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : Represents (tent t) t := by
  have hid : AbsolutelyContinuousOnInterval (fun x : ℝ => x) 0 1 :=
    LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval
  have h : AbsolutelyContinuousOnInterval (tent t) 0 1 :=
    (LipschitzWith.id.min_const t).lipschitzOnWith.absolutelyContinuousOnInterval.sub
      (hid.const_mul t)
  refine ⟨⟨h, by simp [tent, min_eq_left ht.1], by simp [tent, min_eq_right ht.2],
    (split h ht).1⟩, ?_⟩
  rintro u ⟨hu,h0,h1,_⟩
  rw [(split hu ht).2, h0, h1]
  ring

lemma unique {t : ℝ} {z : ℝ → ℝ} (hz : Represents z t) : EqOn z (tent t) (Icc 0 1) := by
  intro x hx
  rw [← (represents hx).2 z hz.1]
  simp_rw [mul_comm (deriv z _)]
  rw [hz.2 (tent x) (represents hx).1]
  simp [tent, min_comm, mul_comm]


theorem certificate :
    Represents (tent (1/4)) (1/4) ∧
    ∀ z, Represents z (1/4) →
      EqOn z (tent (1/4)) (Icc 0 1) ∧
      (∀ x ∈ Ioo (0:ℝ) (1/4), HasDerivAt z 0.75 x) ∧
      (∀ x ∈ Ioo (1/4:ℝ) 1, HasDerivAt z (-0.25) x) ∧
      z (1/4) = 0.1875 ∧ (∫ x in (0:ℝ)..1, deriv z x ^ 2) = 0.1875 := by
  have ht : (1/4:ℝ) ∈ Icc (0:ℝ) 1 := by constructor <;> norm_num
  refine ⟨represents ht, ?_⟩
  intro z hz
  have he := unique hz
  have hh : z (1/4) = 0.1875 := by rw [he ht]; norm_num [tent]
  have near (x : ℝ) (h0 : 0 < x) (h1 : x < 1) : z =ᶠ[𝓝 x] tent (1/4) := by
    filter_upwards [Icc_mem_nhds h0 h1] with y hy
    exact he hy
  refine ⟨he, ?_, ?_, hh, ?_⟩
  · intro x hx
    rw [show (0.75:ℝ) = 1 - 1/4 by norm_num]
    exact (left hx.2).congr_of_eventuallyEq (near x hx.1 (hx.2.trans_le ht.2))
  · intro x hx
    rw [show (-0.25:ℝ) = -(1/4) by norm_num]
    exact (right hx.1).congr_of_eventuallyEq (near x (ht.1.trans_lt hx.1) hx.2)
  · simp_rw [sq]
    exact (hz.2 z hz.1).trans hh

end Arche.Lessons.Astra.ClaimsDevAnaPiecesQuestionTooStiff2.Finger
