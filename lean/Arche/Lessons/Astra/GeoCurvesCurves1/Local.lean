import Arche.Lessons.Astra.GeoCurvesCurves1.Shared

namespace Arche.Lessons.Astra.GeoCurvesCurves1.Local
noncomputable section
open _root_.MeasureTheory Set Filter Topology Metric Complex ComplexConjugate Bornology
open scoped Real ENNReal
open Arche.Lessons.Astra.GeoCurvesCurves1.Shared
open Arche.Lessons.EntirePaths.ResiduePaths Arche.Lessons.SecondProofs.Curves
open Arche.Lessons.PlaneFlows.Shared
variable {γ : ℝ → ℂ} {a b τ : ℝ} {w z : ℂ}

variable {l r : ℝ}

/-- Select a smooth arc on which the normalized chord lies in the cone
|Im z| ≤ |Re z| and has the sign of the parameter displacement. -/
lemma choose (reg : RegularAt γ a b τ) :
    ∃ l r, a < l ∧ l < τ ∧ τ < r ∧ r < b ∧ Arc γ (deriv γ) l r ∧
    ∀ s ∈ Icc l r, ∀ t ∈ Icc l r, s ≤ t →
      (t-s)/2 ≤ ((γ t - γ s) / deriv γ τ).re ∧
      |((γ t - γ s) / deriv γ τ).im| ≤ ((γ t - γ s) / deriv γ τ).re := by
  obtain ⟨⟨u, v, sub, hτ, d⟩, ne⟩ := reg
  have uv := hτ.1.trans hτ.2
  obtain ⟨hd, cd, _⟩ := onePiece d uv.le
  have c := cd.continuousAt (isOpen_Ioo.mem_nhds hτ)
  have cq : ContinuousAt (fun t => ‖deriv γ t / deriv γ τ - 1‖) τ :=
    ((c.div_const _).sub continuousAt_const).norm
  have e : ‖deriv γ τ / deriv γ τ - 1‖ < 1 / 2 := by rw [div_self ne, sub_self, norm_zero]; norm_num
  have ok := inter_mem (isOpen_Ioo.mem_nhds hτ) (cq.eventually_lt_const e)
  obtain ⟨l,r,_,nh,s⟩ := exists_Icc_mem_subset_of_mem_nhds ok
  have ht := mem_interior_iff_mem_nhds.mpr nh
  rw [interior_Icc] at ht
  have lr := (ht.1.trans ht.2).le
  have on := s.trans (inter_subset_left)
  have al := (sub (left_mem_Icc.mpr uv.le)).1.trans_lt (on (left_mem_Icc.mpr lr)).1
  have rb := (on (right_mem_Icc.mpr lr)).2.trans_le (sub (right_mem_Icc.mpr uv.le)).2
  refine ⟨l,r,al,ht.1,ht.2,rb,⟨lr, cd.mono on, fun x hx =>
    (hd x (on hx)).hasDerivWithinAt⟩, ?_⟩
  intro x hx y hy xy
  let c := deriv γ τ
  have D (t) (ht : t ∈ Icc l r) :
      HasDerivAt (fun t : ℝ => γ t / c - t) (deriv γ t / c - 1) t :=
    ((hd t (on ht)).div_const c).sub (hasDerivAt_id t).ofReal_comp
  have q (t) (ht : t ∈ Icc l r) : ‖deriv γ t / c - 1‖ ≤ 1/2 :=
    le_of_lt (s ht).2
  have m := (convex_Icc l r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (D t ht).hasDerivWithinAt) q hx hy
  rw [Real.norm_of_nonneg (sub_nonneg.mpr xy),
    show γ y / c - (y : ℂ) - (γ x / c - x) = (γ y - γ x) / c - ((y-x : ℝ) : ℂ) by
      push_cast; ring] at m
  have re := (abs_le.mp ((abs_re_le_norm _).trans m)).1
  have im := (abs_im_le_norm _).trans m
  rw [sub_re, ofReal_re] at re
  rw [sub_im, ofReal_im, sub_zero] at im
  dsimp only [c] at re im
  constructor <;> linarith

/-- On the rest of the path, the arc integral is continuous even at corners
of the parameterization. Only integrability of its speed is needed. -/
lemma contArc (p : Closed γ a b) (al : a ≤ l) (lr : l ≤ r) (rb : r ≤ b)
    (hw : w ∉ trace γ l r) : ContinuousAt (arcInt γ (deriv γ) l r) w := by
  obtain ⟨le,i,_⟩ := regular p
  have c := p.cont.mono (Icc_subset_Icc al rb)
  have iv : IntervalIntegrable (deriv γ) volume l r :=
    i.mono_set (by rw [uIcc_of_le le, uIcc_of_le lr]; exact Icc_subset_Icc al rb)
  have compact := isCompact_Icc.image_of_continuousOn c
  obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.mp compact.isClosed.isOpen_compl w hw
  have sub : uIoc l r ⊆ Icc l r := by rw [uIoc_of_le lr]; exact Ioc_subset_Icc_self
  have far {z : ℂ} (hz : z ∈ ball w (ρ / 2)) {t : ℝ} (ht : t ∈ Icc l r) :
      ρ/2 ≤ ‖γ t - z‖ := by
    have d : ρ ≤ dist (γ t) w := not_lt.mp fun h => hb h ⟨t, ht, rfl⟩
    rw [mem_ball] at hz
    rw [← dist_eq_norm]; linarith [dist_triangle (γ t) z w]
  refine intervalIntegral.continuousAt_of_dominated_interval
    (F := fun z t => deriv γ t / (γ t - z)) (bound := fun t => ‖deriv γ t‖ / (ρ/2))
    ?_ ?_ (iv.norm.div_const _) ?_
  · refine .of_forall fun z => ?_
    have mg := ((c.mono sub).aestronglyMeasurable (μ := volume) measurableSet_uIoc).aemeasurable
    have mv : IntegrableOn (deriv γ) (uIoc l r) := intervalIntegrable_iff.mp iv
    exact (Integrable.aemeasurable mv |>.div (mg.sub aemeasurable_const)).aestronglyMeasurable
  · filter_upwards [ball_mem_nhds w (show 0 < ρ/2 by positivity)] with z hz
    refine .of_forall fun t ht => ?_
    rw [norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) (far hz (sub ht))
  · refine .of_forall fun t ht => ?_
    have n : γ t - w ≠ 0 := fun e => hw ⟨t, sub ht, sub_eq_zero.mp e⟩
    have ct : ContinuousAt (fun z => γ t - z) w := by fun_prop
    exact (continuousAt_const (y := deriv γ t)).div ct n
end
end Arche.Lessons.Astra.GeoCurvesCurves1.Local

