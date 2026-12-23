import Mathlib
namespace Arche.Lessons.ComplexAnalysis.Primitive
open Filter Metric Set MeasureTheory
open scoped Topology
noncomputable section

def seg (f : ℂ → ℂ) (x y : ℂ) :=
  (∫ t : ℝ in 0..1, f (AffineMap.lineMap x y t)) * (y-x)

lemma reverseSeg (f : ℂ → ℂ) (x y : ℂ) : seg f y x = -seg f x y := by
  have e := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
    (fun t : ℝ => f (AffineMap.lineMap x y t)) 1
  simp only [sub_self, sub_zero, AffineMap.lineMap_apply_module, sub_sub_cancel,
    add_comm] at e
  unfold seg
  simp only [AffineMap.lineMap_apply_module, add_comm]
  rw [e]
  ring

-- A finite concatenation records endpoints and the sum of the piece integrals.
inductive Pieces (D : Set ℂ) (f : ℂ → ℂ) : ℂ → ℂ → ℂ → Prop
  | arc (g v : ℝ → ℂ) (a b : ℝ) (hg : MapsTo g (uIcc a b) D)
      (hd : ∀ t ∈ uIcc a b, HasDerivAt g (v t) t)
      (hv : ContinuousOn v (uIcc a b)) :
      Pieces D f (g a) (g b) (∫ t in a..b, v t * f (g t))
  | join {x y z u w} : Pieces D f x y u → Pieces D f y z w → Pieces D f x z (u+w)

lemma endpoints {D : Set ℂ} {f F : ℂ → ℂ} (hc : ContinuousOn f D)
    (hF : ∀ z ∈ D, HasDerivAt F (f z) z) {x y u} (p : Pieces D f x y u) :
    u = F y - F x := by
  induction p with
  | arc g v a b hg hd hv =>
    have cg : ContinuousOn g (uIcc a b) := fun t ht =>
      (hd t ht).continuousAt.continuousWithinAt
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F ∘ g)
      (fun t ht => (hF _ (hg ht)).scomp t (hd t ht))
      (hv.mul (hc.comp cg hg)).intervalIntegrable
  | join _ _ ih ij => rw [ih, ij]; ring

/-- ana.complex.primitive.proof. Integrate along radii and use triangle
cancellation to estimate the slope by continuity on short segments. -/
theorem primitive (f : ℂ → ℂ) (a : ℂ) (r : ℝ)
    (hc : ContinuousOn f (ball a r))
    (ht : ∀ x ∈ ball a r, ∀ y ∈ ball a r, ∀ z ∈ ball a r,
      seg f x y + seg f y z + seg f z x = 0) :
    (∀ z ∈ ball a r, HasDerivAt (seg f a) (f z) z) ∧
    ∀ x u, Pieces (ball a r) f x x u → u = 0 := by
  have H : ∀ z ∈ ball a r, HasDerivAt (seg f a) (f z) z := by
    intro z hz
    have ha : a ∈ ball a r := mem_ball_self (lt_of_le_of_lt dist_nonneg (mem_ball.mp hz))
    rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp
      (hc.continuousAt (isOpen_ball.mem_nhds hz)) (ε/2) (by positivity)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (isOpen_ball.mem_nhds hz), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z hδ)]
      with y hy hyr hyd
    have ne : y - z ≠ 0 := sub_ne_zero.mpr hy
    have e := ht a ha z hz y hyr
    rw [reverseSeg f a y] at e
    have eq : seg f a y - seg f a z = seg f z y := by linear_combination -e
    let g := fun t : ℝ => f (AffineMap.lineMap z y t)
    have cg : ContinuousOn g (uIcc 0 1) := by
      apply hc.comp (by simp only [AffineMap.lineMap_apply_module]; fun_prop : ContinuousOn
        (fun t : ℝ => AffineMap.lineMap z y t) (uIcc 0 1))
      rw [uIcc_of_le zero_le_one]
      exact fun _ ht' => (convex_ball a r).lineMap_mem hz hyr ht'
    rw [dist_eq_norm, slope_def_field, eq, seg, mul_div_cancel_right₀ _ ne]
    change ‖(∫ t in (0:ℝ)..1, g t) - f z‖ < ε
    have sub := intervalIntegral.integral_sub (μ := volume) cg.intervalIntegrable
      (intervalIntegrable_const (c := f z))
    simp only [intervalIntegral.integral_const, sub_zero, one_smul] at sub
    rw [← sub]
    refine lt_of_le_of_lt (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := ε/2) ?_) (by simp; linarith)
    intro t ht'
    rw [uIoc_of_le zero_le_one] at ht'
    exact le_of_lt (by
      rw [← dist_eq_norm]
      exact hd ((convex_ball z δ).lineMap_mem (mem_ball_self hδ) hyd
        ⟨ht'.1.le, ht'.2⟩))
  exact ⟨H, fun x u p => (endpoints hc H p).trans (sub_self _)⟩
end
end Arche.Lessons.ComplexAnalysis.Primitive
