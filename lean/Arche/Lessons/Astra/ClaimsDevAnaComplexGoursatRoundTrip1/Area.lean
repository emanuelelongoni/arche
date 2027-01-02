import Arche.Lessons.Astra.ClaimsDevAnaComplexGoursatRoundTrip1.Shared
import Arche.Lessons.ComplexAnalysis.Goursat
namespace Arche.Lessons.Astra.ClaimsDevAnaComplexGoursatRoundTrip1.Area
open Arche.Lessons.ComplexAnalysis.Primitive Arche.Lessons.ComplexAnalysis.Goursat
open Shared Complex MeasureTheory Metric Set
open scoped ComplexConjugate
noncomputable section

def loop (f : ℂ → ℂ) (x y z : ℂ) := seg f x y + seg f y z + seg f z x
def base (z : ℂ) := conj z / (2*I)
variable {a : ℂ} {r : ℝ} {f : ℂ → ℂ}

lemma subtract (hc : ContinuousOn f (ball a r)) {x y z : ℂ}
    (hx : x ∈ ball a r) (hy : y ∈ ball a r) (hz : z ∈ ball a r) :
    loop (f - base) x y z = loop f x y z - (area x y z : ℂ) := by
  have diff (u v : ℂ) (hu : u ∈ ball a r) (hv : v ∈ ball a r) :
      seg (f - base) u v = seg f u v - seg conj u v / (2*I) := by
    have h : ContinuousOn (fun t : ℝ => f (AffineMap.lineMap u v t)) (uIcc 0 1) := by
      apply hc.comp (AffineMap.lineMap_continuous.continuousOn)
      rw [uIcc_of_le zero_le_one]
      exact fun _ ht => (convex_ball a r).lineMap_mem hu hv ht
    have k : Continuous (fun t : ℝ => base (AffineMap.lineMap u v t)) := by
      unfold base; fun_prop
    simp only [seg,Pi.sub_apply]
    rw [intervalIntegral.integral_sub h.intervalIntegrable (k.intervalIntegrable 0 1)]
    simp only [base,intervalIntegral.integral_div]
    ring
  unfold loop
  rw [diff x y hx hy,diff y z hy hz,diff z x hz hx]
  have eq : (seg conj x y + seg conj y z + seg conj z x)/(2*I) = (area x y z : ℂ) := by
    rw [triangle,mul_div_cancel_left₀ _ (by simp)]
  linear_combination -eq

lemma flat (hc : ContinuousOn f (ball a r)) {x y z : ℂ}
    (hx : x ∈ ball a r) (hy : y ∈ ball a r) (hz : z ∈ ball a r)
    (h : Collinear ℝ ({x,y,z} : Set ℂ)) : loop f x y z = 0 := by
  have aux {u v w : ℂ} (hu : u ∈ ball a r) (hw : w ∈ ball a r) (b : Wbtw ℝ u v w) :
      seg f u v + seg f v w + seg f w u = 0 := by
    obtain ⟨t,ht,rfl⟩ := b
    rw [splitSeg (hc.mono ((convex_ball a r).segment_subset hu hw)) ht,reverseSeg f u w,add_neg_cancel]
  unfold loop
  rcases h.wbtw_or_wbtw_or_wbtw with b|b|b
  · exact aux hx hz b
  · linear_combination aux hy hx b
  · linear_combination aux hz hy b

theorem characterize (hc : ContinuousOn f (ball a r)) :
    (∀ x ∈ ball a r, ∀ y ∈ ball a r, ∀ z ∈ ball a r,
      ¬ Collinear ℝ ({x,y,z} : Set ℂ) → 0 ≤ area x y z → loop f x y z = (area x y z : ℂ)) ↔
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball a r) ∧ ContinuousOn (deriv F) (ball a r) ∧
      ∀ z ∈ ball a r, f z = conj z / (2*I) + deriv F z := by
  have cg : ContinuousOn (f - base) (ball a r) :=
    hc.sub (by unfold base; fun_prop)
  constructor
  · intro h
    have zero : ∀ x ∈ ball a r, ∀ y ∈ ball a r, ∀ z ∈ ball a r, loop (f-base) x y z = 0 := by
      intro x hx y hy z hz
      by_cases col : Collinear ℝ ({x,y,z} : Set ℂ)
      · exact flat cg hx hy hz col
      rcases le_total 0 (area x y z) with pos|neg
      · rw [subtract hc hx hy hz,h x hx y hy z hz col pos,sub_self]
      have col' : ¬ Collinear ℝ ({x,z,y} : Set ℂ) := by rwa [Set.pair_comm z y]
      have pos : 0 ≤ area x z y := by unfold area at *; linarith
      have rev := subtract hc hx hz hy
      rw [h x hx z hz y hy col' pos,sub_self] at rev
      unfold loop at *
      rw [reverseSeg _ z x,reverseSeg _ y z,reverseSeg _ x y] at rev
      linear_combination -rev
    have d := (primitive _ a r cg zero).1
    refine ⟨seg (f-base) a, fun z hz => (d z hz).differentiableAt.differentiableWithinAt,
      cg.congr (fun z hz => (d z hz).deriv), ?_⟩
    intro z hz
    rw [(d z hz).deriv,Pi.sub_apply,base]
    ring
  · rintro ⟨F,hF,_,he⟩ x hx y hy z hz _ _
    have dg : DifferentiableOn ℂ (f-base) (ball a r) := by
      apply (hF.deriv isOpen_ball).congr
      intro u hu
      rw [Pi.sub_apply,he u hu,base]
      ring
    apply sub_eq_zero.mp
    rw [← subtract hc hx hy hz]
    apply goursat _ isOpen_ball x hx _ cg (fun w hw _ => dg w hw) ⟨x,y,z⟩
    apply convexHull_min _ (convex_ball a r)
    exact Set.insert_subset hx (Set.insert_subset hy (Set.singleton_subset_iff.mpr hz))
end
end Arche.Lessons.Astra.ClaimsDevAnaComplexGoursatRoundTrip1.Area
