import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaLaplaceUniquePriceOfPromises2.Swing
noncomputable section
open Real Set

structure Motion (k : ℝ) (f x v : ℝ → ℝ) : Prop where
  rest : x 0 = 0
  still : v 0 = 0
  dx : ∀ t ≥ 0, HasDerivWithinAt x (v t) (Ici 0) t
  dv : ∀ t ≥ 0, HasDerivWithinAt v (f t - k*x t) (Ici 0) t

def grows (x : ℝ → ℝ) := ∀ M : ℝ, ∃ t ≥ 0, M < |x t|

lemma unique {k : ℝ} {f x v y w : ℝ → ℝ} (hk : 0 < k)
    (h : Motion k f x v) (g : Motion k f y w) : EqOn x y (Ici 0) := by
  let E := fun t => k*(x t-y t)^2+(v t-w t)^2
  have d (t : ℝ) (ht : t ∈ Ici (0:ℝ)) : HasDerivWithinAt E 0 (Ici 0) t := by
    convert ((((h.dx t ht).sub (g.dx t ht)).pow 2).const_mul k).add
      (((h.dv t ht).sub (g.dv t ht)).pow 2) using 1
    simp only [Pi.sub_apply]
    ring
  intro t ht
  have e : E t = E 0 := (convex_Ici (0:ℝ)).is_const_of_fderivWithin_eq_zero
    (𝕜 := ℝ) (fun s hs => (d s hs).differentiableWithinAt)
    (fun s hs => by rw [(d s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici _ s hs)]; simp)
    ht (le_refl (0:ℝ))
  simp only [E,h.rest,g.rest,h.still,g.still] at e
  by_contra hn
  nlinarith [mul_pos hk (sq_pos_of_ne_zero (sub_ne_zero.mpr hn)),sq_nonneg (v t-w t)]

def Result (k : ℝ) (f x v : ℝ → ℝ) (answer : Prop) :=
  Motion k f x v ∧ ∀ y w, Motion k f y w → EqOn y x (Ici 0) ∧ (grows y ↔ answer)

lemma result {k : ℝ} {f x v : ℝ → ℝ} {a : Prop} (hk : 0 < k)
    (h : Motion k f x v) (ha : grows x ↔ a) : Result k f x v a := by
  refine ⟨h,fun y w hy => ?_⟩
  have e := unique hk hy h
  refine ⟨e, Iff.trans ?_ ha⟩
  constructor <;> intro hg M <;> obtain ⟨t,ht,hm⟩ := hg M <;>
    exact ⟨t,ht,by simpa [e (show t ∈ Ici (0:ℝ) from ht)] using hm⟩

theorem which_grow :
    Result 1 (fun t => sin (2*t)) (fun t => (2*sin t-sin (2*t))/3)
      (fun t => (2*cos t-2*cos (2*t))/3) False ∧
    Result 1 cos (fun t => t*sin t/2) (fun t => (sin t+t*cos t)/2) True ∧
    Result 4 (fun t => sin (2*t)) (fun t => sin (2*t)/8-t*cos (2*t)/4)
      (fun t => t*sin (2*t)/2) True ∧
    Result 1 (fun _ => 1) (fun t => 1-cos t) sin False := by
  refine ⟨result (by norm_num) ?_ ?_,result (by norm_num) ?_ ?_,
    result (by norm_num) ?_ ?_,result (by norm_num) ?_ ?_⟩
  · refine ⟨by simp,by simp,?_,?_⟩
    · intro t _
      apply HasDerivAt.hasDerivWithinAt
      convert (((hasDerivAt_sin t).const_mul 2).sub
        ((hasDerivAt_id' t).const_mul 2).sin).div_const 3 using 1
      ring
    · intro t _
      apply HasDerivAt.hasDerivWithinAt
      convert (((hasDerivAt_cos t).const_mul 2).sub
        (((hasDerivAt_id' t).const_mul 2).cos.const_mul 2)).div_const 3 using 1
      ring
  · simp only [iff_false]
    intro h
    obtain ⟨t,_,ht⟩ := h 1
    rw [lt_abs] at ht
    rcases ht with h|h <;> linarith [neg_one_le_sin t,sin_le_one t,neg_one_le_sin (2*t),sin_le_one (2*t)]
  · refine ⟨by simp,by simp,?_,?_⟩
    · intro t _
      apply HasDerivAt.hasDerivWithinAt
      convert ((hasDerivAt_id' t).mul (hasDerivAt_sin t)).div_const 2 using 1
      ring
    · intro t _
      apply HasDerivAt.hasDerivWithinAt
      convert ((hasDerivAt_sin t).add ((hasDerivAt_id' t).mul (hasDerivAt_cos t))).div_const 2 using 1
      ring
  · rw [iff_true]
    intro M
    obtain ⟨n,hn⟩ := exists_nat_gt (2*M)
    refine ⟨π/2+n*(2*π),by positivity,?_⟩
    dsimp only
    rw [sin_add_nat_mul_two_pi,sin_pi_div_two]
    apply lt_of_lt_of_le _ (le_abs_self _)
    nlinarith [pi_gt_three, show 0 ≤ (n:ℝ) by positivity]
  · refine ⟨by simp,by simp,?_,?_⟩
    · intro t _
      apply HasDerivAt.hasDerivWithinAt
      have d := (hasDerivAt_id' t).const_mul 2
      convert (d.sin.div_const 8).sub (((hasDerivAt_id' t).mul d.cos).div_const 4) using 1
      ring
    · intro t _
      apply HasDerivAt.hasDerivWithinAt
      convert ((hasDerivAt_id' t).mul ((hasDerivAt_id' t).const_mul 2).sin).div_const 2 using 1
      ring
  · rw [iff_true]
    intro M
    obtain ⟨n,hn⟩ := exists_nat_gt (4*M)
    refine ⟨n*π,by positivity,?_⟩
    dsimp only
    rw [show 2*((n:ℝ)*π) = 0+n*(2*π) by ring,sin_add_nat_mul_two_pi,cos_add_nat_mul_two_pi,
      sin_zero,cos_zero]
    apply lt_of_lt_of_le _ (neg_le_abs _)
    nlinarith [pi_gt_three, show 0 ≤ (n:ℝ) by positivity]
  · refine ⟨by simp,by simp,?_,?_⟩
    · intro t _
      simpa using ((hasDerivAt_cos t).const_sub 1).hasDerivWithinAt (s := Ici 0)
    · intro t _
      simpa using (hasDerivAt_sin t).hasDerivWithinAt (s := Ici 0)
  · rw [iff_false]
    intro h
    obtain ⟨t,_,ht⟩ := h 2
    rw [lt_abs] at ht
    rcases ht with h|h <;> linarith [neg_one_le_cos t,cos_le_one t]
open MeasureTheory Filter Topology
#check integral_Ioi_of_hasDerivAt_of_tendsto
#check integral_mul_deriv_eq_deriv_mul_of_integrable
#check integral_mul_deriv_eq_deriv_mul_of_integrable_Ioi
#check integral_exp_mul_complex_Ioi
#check integrableOn_exp_mul_complex_Ioi
#check integrable_of_integral_ne_zero
#check Integrable.norm
#check integrable_norm_iff
#check tendsto_norm_nhds_zero_iff
#check tendsto_id
#check Filter.Tendsto.const_mul_atTop
#check Complex.hasDerivAt_ofReal
