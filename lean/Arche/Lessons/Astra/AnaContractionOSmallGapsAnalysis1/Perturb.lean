import Arche.Lessons.Astra.AnaContractionOSmallGapsAnalysis1.Shared

namespace Arche.Lessons.Astra.AnaContractionOSmallGapsAnalysis1.Perturb
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open Arche.Lessons.Contractions.Gronwall
open Arche.Lessons.Astra.AnaContractionOSmallGapsAnalysis1.Shared

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {a c s t : ℝ} {b ω : WithTop ℝ} {U K : Set E} {F : ℝ × E → E} {p : E}
  {x y : ℝ → E} {S : Set ℝ}

/-- Step 1. Insert the velocity F(s,y(s)). For the state discrepancy keep
the integral. For the discrepancy of the laws bound its integral uniformly
on the shortened interval before applying Grönwall. -/
theorem estimate {G : ℝ × E → E} {L ε : ℝ} (hl : 0 ≤ L) (he : 0 ≤ ε)
    (cf : ContinuousOn F (Icc a c ×ˢ U)) (cg : ContinuousOn G (Icc a c ×ˢ U))
    (lip : ∀ s ∈ Icc a c, ∀ u ∈ U, ∀ v ∈ U, ‖F (s,u) - F (s,v)‖ ≤ L * ‖u-v‖)
    (change : ∀ s ∈ Icc a c, ∀ u ∈ U, ‖F (s,u) - G (s,u)‖ ≤ ε)
    (hx : Solves F U (Icc a c) x) (hy : Solves G U (Icc a c) y) (ht : t ∈ Icc a c) :
    ‖x t - y t‖ ≤ (‖x a - y a‖ + ε*(t-a)) * Real.exp (L*(t-a)) := by
  let f := fun u => F (u,x u) - F (u,y u)
  let g := fun u => F (u,y u) - G (u,y u)
  have f1 : ContinuousOn (fun u => F (u,x u)) (Icc a c) :=
    cf.comp (continuousOn_id.prodMk hx.cont) (fun _ hu => ⟨hu,hx.maps hu⟩)
  have f2 : ContinuousOn (fun u => F (u,y u)) (Icc a c) :=
    cf.comp (continuousOn_id.prodMk hy.cont) (fun _ hu => ⟨hu,hy.maps hu⟩)
  have g2 : ContinuousOn (fun u => G (u,y u)) (Icc a c) :=
    cg.comp (continuousOn_id.prodMk hy.cont) (fun _ hu => ⟨hu,hy.maps hu⟩)
  have f' : ContinuousOn f (Icc a c) := f1.sub f2
  have g' : ContinuousOn g (Icc a c) := f2.sub g2
  have u' : ContinuousOn (fun s => ‖x s - y s‖) (Icc a c) := (hx.cont.sub hy.cont).norm
  refine gronwall (u'.mono (Icc_subset_Icc_right ht.2)) hl ?_ (right_mem_Icc.mpr ht.1)
  intro s hs
  have sc : s ∈ Icc a c := ⟨hs.1,hs.2.trans ht.2⟩
  have sum : (∫ z in a..s, f z) + (∫ z in a..s, g z) = (x s - y s) - (x a - y a) := by
    rw [← intervalIntegral.integral_add (integ f' sc) (integ g' sc)]
    apply recover (x := fun u => x u - y u) (b := c) (f'.add g') _ sc
    intro z hz
    dsimp [f,g]
    rw [sub_add_sub_cancel]
    exact (hx.deriv z hz).sub (hy.deriv z hz)
  have bound : ‖∫ z in a..s, f z‖ ≤ L * ∫ z in a..s, ‖x z-y z‖ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.norm_integral_le_of_norm_le hs.1
      (.of_forall fun z hz => ?_) ((integ u' sc).const_mul L)
    have h : z ∈ Icc a c := ⟨hz.1.le,hz.2.trans sc.2⟩
    exact lip z h _ (hx.maps h) _ (hy.maps h)
  have small : ‖∫ z in a..s, g z‖ ≤ ε * (t-a) := by
    apply le_trans (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε) ?_)
    · rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right hs.2 _) he
    · rw [uIoc_of_le hs.1]
      intro z hz
      have h : z ∈ Icc a c := ⟨hz.1.le,hz.2.trans sc.2⟩
      exact change z h _ (hy.maps h)
  have tri := norm_le_norm_add_norm_sub' (x s - y s) (x a - y a)
  rw [← sum] at tri
  exact tri.trans ((add_le_add_right ((norm_add_le _ _).trans (add_le_add bound small)) _).trans_eq
    (by ring))
end
end Arche.Lessons.Astra.AnaContractionOSmallGapsAnalysis1.Perturb

