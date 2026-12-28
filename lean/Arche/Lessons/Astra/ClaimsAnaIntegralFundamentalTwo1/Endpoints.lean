import Mathlib

open Set Filter MeasureTheory
open scoped Topology

noncomputable section
namespace Arche.Lessons.Astra.ClaimsAnaIntegralFundamentalTwo1.Endpoints
set_option autoImplicit false

def road (x : ℝ) := 30*x^2 - 4*x^3
def rate (x : ℝ) := 60*x - 12*x^2

lemma slope_road (x : ℝ) : HasDerivAt road (rate x) x := by
  unfold road rate
  convert (((hasDerivAt_id' x).pow 2).const_mul 30).sub
    (((hasDerivAt_id' x).pow 3).const_mul 4) using 1
  ring

theorem stage :
    (∀ x, HasDerivAt road (rate x) x) ∧ road 0 = 0 ∧ road 5 = 250 ∧
    (∫ x in (0:ℝ)..5, rate x) = 250 ∧
    ∀ F : ℝ → ℝ, (∀ x ∈ Icc (0:ℝ) 5, HasDerivWithinAt F (rate x) (Icc 0 5) x) →
      F 5 - F 0 = 250 := by
  have hi : IntervalIntegrable rate volume 0 5 :=
    Continuous.intervalIntegrable (by unfold rate; fun_prop) _ _
  have h : (∫ x in (0:ℝ)..5, rate x) = 250 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => slope_road x) hi]
    norm_num [road]
  refine ⟨slope_road,by norm_num [road],by norm_num [road],h,?_⟩
  intro F hf
  have hc : ContinuousOn F (Icc 0 5) := fun x hx => (hf x hx).continuousWithinAt
  have hd : ∀ x ∈ Ioo (0:ℝ) 5, HasDerivAt F (rate x) x := fun x hx =>
    (hf x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) hc hd hi).symm.trans h

def square (x : ℝ) := x^2

theorem where_is_xi :
    (∀ x, HasDerivAt square (2*x) x) ∧
    (square 5 - square 1) / (5-1) = 6 ∧
    (3:ℝ) ∈ Ioo (1:ℝ) 5 ∧
    (∀ x, deriv square x = (square 5 - square 1) / (5-1) ↔ x = 3) ∧
    ∀ a b : ℝ, a < b → (a+b)/2 ∈ Ioo a b ∧
      ∀ x, deriv square x = (square b - square a) / (b-a) ↔ x = (a+b)/2 := by
  have h (x : ℝ) : HasDerivAt square (2*x) x := by
    simpa [square] using! (hasDerivAt_id' x).pow 2
  have g (a b : ℝ) (hab : a < b) (x : ℝ) :
      deriv square x = (square b - square a) / (b-a) ↔ x = (a+b)/2 := by
    have e : (square b - square a) / (b-a) = a+b := by
      rw [div_eq_iff (sub_ne_zero.mpr hab.ne')]
      unfold square; ring
    rw [e,(h x).deriv]
    constructor <;> intro hx <;> linarith
  refine ⟨h,by norm_num [square],by norm_num,?_,fun a b hab => ⟨⟨by linarith,by linarith⟩,g a b hab⟩⟩
  intro x
  rw [g 1 5 (by norm_num)]
  norm_num

end Arche.Lessons.Astra.ClaimsAnaIntegralFundamentalTwo1.Endpoints

namespace Arche.Lessons.Astra.ClaimsAnaIntegralFundamentalTwo1.Endpoints
set_option autoImplicit false

lemma flat {F : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOn F (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt F 0 x) : F a = F b := by
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f' := fun _ => (0:ℝ)) hab hc hd intervalIntegrable_const
  simpa [sub_eq_zero,eq_comm] using H

theorem one_corner (F : ℝ → ℝ) (hc : ContinuousOn F (Icc 0 1))
    (hd : ∀ x ∈ Ioo (0:ℝ) 1, x ≠ 1/2 → HasDerivAt F 0 x) :
    (∀ x ∈ Icc (0:ℝ) (1/2), F x = F (1/2)) ∧
    (∀ x ∈ Icc (1/2:ℝ) 1, F x = F (1/2)) ∧ F 0 = F 1 := by
  have left (x : ℝ) (hx : x ∈ Icc (0:ℝ) (1/2)) : F x = F (1/2) := by
    refine flat hx.2 (hc.mono (Icc_subset_Icc hx.1 (by norm_num))) ?_
    intro y hy
    exact hd y ⟨hx.1.trans_lt hy.1,hy.2.trans (by norm_num)⟩ hy.2.ne
  have right (x : ℝ) (hx : x ∈ Icc (1/2:ℝ) 1) : F x = F (1/2) := by
    refine (flat hx.1 (hc.mono (Icc_subset_Icc (by norm_num) hx.2)) ?_).symm
    intro y hy
    exact hd y ⟨lt_trans (by norm_num) hy.1,hy.2.trans_le hx.2⟩ hy.1.ne'
  exact ⟨left,right,(left 0 (by norm_num)).trans (right 1 (by norm_num)).symm⟩

def step (x : ℝ) : ℝ := if x ≤ 1/2 then 0 else 1

lemma step_flat (x : ℝ) (h : x ≠ 1/2) : HasDerivAt step 0 x := by
  rcases h.lt_or_gt with hl|hr
  · apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hl] with y hy
    exact ite_eq_left hy.le
  · apply (hasDerivAt_const x (1:ℝ)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hr] with y hy
    exact ite_eq_right hy.not_ge

theorem one_jump :
    (∀ x ∈ Icc (0:ℝ) (1/2), step x = 0) ∧
    (∀ x ∈ Ioc (1/2:ℝ) 1, step x = 1) ∧
    (∀ x ∈ Icc (0:ℝ) 1, x ≠ 1/2 → HasDerivAt step 0 x) ∧
    step 0 ≠ step 1 ∧ ¬ ContinuousWithinAt step (Icc 0 1) (1/2) := by
  have ne : step 0 ≠ step 1 := by norm_num [step]
  refine ⟨fun _ h => ite_eq_left h.2, fun _ h => ite_eq_right h.1.not_ge,
    fun x _ => step_flat x,ne,?_⟩
  intro hc
  have h : ContinuousOn step (Icc 0 1) := by
    intro x _
    by_cases e : x = 1/2
    · exact e.symm ▸ hc
    · exact (step_flat x e).continuousAt.continuousWithinAt
  exact ne (one_corner step h (fun x _ => step_flat x)).2.2

end Arche.Lessons.Astra.ClaimsAnaIntegralFundamentalTwo1.Endpoints
