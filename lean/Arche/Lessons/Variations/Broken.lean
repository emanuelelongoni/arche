import Mathlib
open Set Filter MeasureTheory intervalIntegral Real
open scoped Topology
noncomputable section
set_option maxHeartbeats 600000
namespace Arche.Lessons.Variations.Broken

def J (v : ℝ → ℝ) := ∫ t in (0:ℝ)..1, (v t ^ 2 - 1)^2
def Smooth (x v : ℝ → ℝ) :=
  ContinuousOn x (Icc 0 1) ∧ ContinuousOn v (Icc 0 1) ∧
  (∀ t ∈ Ioo 0 1, HasDerivAt x (v t) t) ∧ x 0 = 0 ∧ x 1 = 0

lemma zigzag {v : ℝ → ℝ} (h : ∀ t, v t = 1 ∨ v t = -1) : J v = 0 := by
  have z : (fun t => (v t ^ 2 - 1)^2) = fun _ => (0:ℝ) := by
    funext t
    rcases h t with e|e <;> norm_num [e]
  unfold J
  rw [z]
  simp

-- Linear interpolation of slopes gives the parabolic patch by integration.
def V (e t : ℝ) := max (-1) (min 1 ((1/2-t)/e))

lemma patch {e : ℝ} (he : 0 < e) (small : e ≤ 1/2) :
    (∃ x, Smooth x (V e)) ∧ J (V e) ≤ 2*e := by
  have cv : Continuous (V e) := by unfold V; fun_prop
  have rev : (fun t => V e (1-t)) = fun t => -V e t := by
    funext t
    unfold V
    rw [show (1/2-(1-t))/e = -((1/2-t)/e) by ring]
    rcases le_total ((1/2-t)/e) (-1) with l|l
    · rw [min_eq_right (by linarith : (1/2-t)/e ≤ 1), max_eq_left l,
        min_eq_left (by linarith : 1 ≤ -((1/2-t)/e))]
      norm_num
    rcases le_total ((1/2-t)/e) 1 with r|r
    · rw [min_eq_right r, max_eq_right l, min_eq_right (by linarith),
        max_eq_right (by linarith)]
    rw [min_eq_left r, min_eq_right (by linarith : -((1/2-t)/e) ≤ 1),
      max_eq_left (by linarith : -((1/2-t)/e) ≤ -1)]
    norm_num
  constructor
  · let x := fun u => ∫ t in (0:ℝ)..u, V e t
    have d (t : ℝ) : HasDerivAt x (V e t) t :=
      integral_hasDerivAt_right (cv.intervalIntegrable _ _)
        cv.stronglyMeasurable.stronglyMeasurableAtFilter cv.continuousAt
    refine ⟨x, (continuous_iff_continuousAt.mpr fun t => (d t).continuousAt).continuousOn,
      cv.continuousOn, fun t _ => d t, by simp [x], ?_⟩
    have h := integral_comp_sub_left (a := 0) (b := 1) (V e) 1
    rw [rev, intervalIntegral.integral_neg, sub_self, sub_zero] at h
    unfold x
    linarith
  let f := fun t => (V e t ^ 2 - 1)^2
  have cf : Continuous f := by unfold f; fun_prop
  let a := 1/2-e
  let b := 1/2+e
  have left : (∫ t in (0:ℝ)..a, f t) = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_).trans (by simp)
    intro t ht
    rw [uIcc_of_le (show 0 ≤ a by unfold a; linarith)] at ht
    have h : 1 ≤ (1/2-t)/e := (le_div_iff₀ he).mpr (by unfold a at ht; linarith [ht.2])
    norm_num [f,V,min_eq_left h]
  have right : (∫ t in b..1, f t) = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_).trans (by simp)
    intro t ht
    rw [uIcc_of_le (show b ≤ 1 by unfold b; linarith)] at ht
    have h : (1/2-t)/e ≤ -1 := (div_le_iff₀ he).mpr (by unfold b at ht; linarith [ht.1])
    norm_num [f,V,max_eq_left (le_trans (min_le_right _ _) h)]
  have mid := integral_mono_on (show a ≤ b by unfold a b; linarith)
    (cf.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _ :
      IntervalIntegrable (fun _ => (1:ℝ)) volume a b) (by
        intro t _
        have l : -1 ≤ V e t := le_max_left _ _
        have r : V e t ≤ 1 := max_le (by norm_num) (min_le_left _ _)
        have u : V e t ^ 2 ≤ 1 := by nlinarith
        unfold f
        nlinarith [mul_nonneg (sq_nonneg (V e t)) (sub_nonneg.mpr u)])
  rw [intervalIntegral.integral_const, smul_eq_mul] at mid
  have split := integral_add_adjacent_intervals (cf.intervalIntegrable (μ := volume) 0 a)
    (cf.intervalIntegrable a b)
  have total := integral_add_adjacent_intervals (cf.intervalIntegrable (μ := volume) 0 b)
    (cf.intervalIntegrable b 1)
  change (∫ t in (0:ℝ)..1, f t) ≤ _
  unfold a b at *
  linarith

def roof (t : ℝ) := min t (1-t)
def slope (t : ℝ) : ℝ := if t < 1/2 then 1 else -1

/-- x.ana.variations.broken.solution, the attaining roof in the corner class. -/
theorem corner : roof 0 = 0 ∧ roof 1 = 0 ∧ Continuous roof ∧
    (∀ t, t ≠ 1/2 → HasDerivAt roof (slope t) t) ∧ J slope = 0 ∧
    ∀ v, J slope ≤ J v := by
  have z : J slope = 0 := zigzag (by intro t; unfold slope; split <;> simp)
  refine ⟨by norm_num [roof],by norm_num [roof],by unfold roof; fun_prop,?_,z,?_⟩
  · intro t ht
    rcases lt_or_gt_of_ne ht with l|r
    · rw [slope,ite_eq_left l]
      apply (hasDerivAt_id' t).congr_of_eventuallyEq
      filter_upwards [gt_mem_nhds l] with u hu
      exact min_eq_left (by linarith : u ≤ 1-u)
    rw [slope,ite_eq_right r.not_gt]
    apply ((hasDerivAt_id' t).const_sub 1).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds r] with u hu
    exact min_eq_right (by linarith : 1-u ≤ u)
  · intro v
    rw [z]
    exact integral_nonneg zero_le_one fun _ _ => sq_nonneg _


/-- x.ana.variations.broken.solution -/
theorem broken :
    IsGLB {j | ∃ x v, Smooth x v ∧ J v = j} 0 ∧
    (∀ x v, Smooth x v → 0 < J v) ∧
    (∀ v : ℝ → ℝ, (∀ t, v t = 1 ∨ v t = -1) → J v = 0) := by
  refine ⟨⟨?_, ?_⟩, ?_, fun _ => zigzag⟩
  · rintro _ ⟨x,v,_,rfl⟩
    exact integral_nonneg zero_le_one fun _ _ => sq_nonneg _
  · intro j hj
    by_contra! p
    obtain ⟨⟨x,hx⟩,h⟩ := patch (show 0 < min (j/4) (1/2) by positivity) (min_le_right _ _)
    have z := hj (show J (V (min (j/4) (1/2))) ∈ {k | ∃ x v, Smooth x v ∧ J v = k} from ⟨x,_,hx,rfl⟩)
    have zz := z.trans h
    exact (show 2 * min (j/4) (1/2) < j by linarith [min_le_left (j/4) (1/2)]).not_ge zz
  · rintro x v ⟨cx,cv,d,l,r⟩
    unfold J
    apply intervalIntegral.integral_pos zero_lt_one (by fun_prop) (fun _ _ => sq_nonneg _)
    by_contra! hz
    have unit (t : ℝ) (ht : t ∈ Icc 0 1) : v t = 1 ∨ v t = -1 := by
      have e : v t ^ 2 - 1 = 0 := by nlinarith [hz t ht]
      exact sq_eq_one_iff.mp (by linarith)
    have nozero (t : ℝ) (ht : t ∈ Icc 0 1) : v t ≠ 0 := by
      rcases unit t ht with h|h <;> rw [h] <;> norm_num
    have constant (t : ℝ) (ht : t ∈ Icc 0 1) : v t = v 0 := by
      have iv := intermediate_value_uIcc (f := v) (a := 0) (b := t)
        (cv.mono (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc le_rfl ht.2))
      by_contra ne
      have mem : (0:ℝ) ∈ uIcc (v 0) (v t) := by
        rcases unit 0 (left_mem_Icc.mpr zero_le_one) with h|h <;>
          rcases unit t ht with k|k <;> simp [h,k] at ne ⊢
      obtain ⟨u,hu,zu⟩ := iv mem
      rw [uIcc_of_le ht.1] at hu
      exact nozero u ⟨hu.1,hu.2.trans ht.2⟩ zu
    have eq := integral_eq_sub_of_hasDerivAt_of_le zero_le_one cx d
      (cv.intervalIntegrable_of_Icc zero_le_one)
    rw [intervalIntegral.integral_congr (g := fun _ => v 0)
      (by rw [uIcc_of_le zero_le_one]; exact constant),l,r] at eq
    exact nozero 0 (left_mem_Icc.mpr zero_le_one) (by simpa using eq)

end Arche.Lessons.Variations.Broken
