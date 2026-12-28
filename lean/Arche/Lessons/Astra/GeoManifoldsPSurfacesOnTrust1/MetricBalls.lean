import Arche.Lessons.Riemannian.Distance
import Arche.Lessons.Astra.GeoRiemannianPSurfacesOnTrust1.Star
import Arche.Lessons.Astra.GeoManifoldsPSurfacesOnTrust1.Cover

/-! Comparing the two distance conventions on a small convex ball. -/

noncomputable section
namespace Arche.Lessons.Astra.GeoManifoldsPSurfacesOnTrust1.MetricBalls
open Set TopologicalSpace
open scoped ContDiff Manifold ENNReal
open Cover

open Bundle Manifold
open Arche.Lessons.Riemannian
open Arche.Lessons.Astra.GeoRiemannianPSurfacesOnTrust1.Star (Coordinates)

section

variable {M E : Type} [TopologicalSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ChartedSpace E M]

/-- The coordinates of the convex-ball theorem give a diffeomorphism
on the subtype of the open set, as required in the good-cover theorem. -/
lemma diffeo (W : Opens M) (h : Coordinates 𝓘(ℝ,E) (W : Set M)) :
    Nonempty (W ≃ₘ⟮𝓘(ℝ,E),𝓘(ℝ,E)⟯ E) := by
  obtain ⟨f, g, df, dg, hg, left, right⟩ := h
  let G : E → W := fun x => ⟨g x, hg x⟩
  refine ⟨{ toFun := fun x => f x.val
            invFun := G
            left_inv := fun x => Subtype.ext (left x.property)
            right_inv := fun x => right (mem_univ x)
            contMDiff_toFun := ?_
            contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff W G).mp dg }⟩
  exact fun x => contMDiffAt_subtype_iff.mpr (df.contMDiffAt (W.isOpen.mem_nhds x.property))

end

variable {M E : Type} [MetricSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ChartedSpace E M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ,E) x)]
    [IsRiemannianManifold 𝓘(ℝ,E) M]

/-- Every piecewise smooth competitor bounds the ambient Riemannian distance. -/
lemma lower {c : ℝ → M} {a b : ℝ} (hc : Distance.IsCurve E c a b) :
    edist (c a) (c b) ≤ pathELength 𝓘(ℝ,E) c a b := by
  induction hc with
  | start => simp
  | @step b d h le sm ih =>
    rw [← pathELength_add h.le le]
    apply (edist_triangle _ (c b) _).trans
    apply add_le_add ih
    rw [IsRiemannianManifold.out (I := 𝓘(ℝ,E))]
    exact riemannianEDist_le_pathELength (sm.of_le (by simp)) rfl rfl le

variable [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Where a smooth minimizer is supplied by the convex-ball theorem, the
two infima (piecewise smooth and C¹) agree. Only local agreement is needed. -/
lemma agrees {x y : M} {c : ℝ → M}
    (sm : ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,E) ∞ c (Icc 0 1)) (h : c 0 = x) (k : c 1 = y)
    (len : pathELength 𝓘(ℝ,E) c 0 1 = edist x y) : Distance.dist E x y = edist x y := by
  subst x y
  refine le_antisymm ((Distance.dist_le (Distance.IsCurve.step .start zero_le_one sm)).trans_eq len)
    (Distance.le_dist (fun γ a b hg ha hb => ?_))
  rw [← ha, ← hb]
  exact lower hg

variable [FiniteDimensional ℝ E] [ConnectedSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ,E) x)]

lemma shrink {x : M} {U : Set M} {R : ℝ≥0∞} (hr : 0 < R)
    (paths : ∀ y ∈ Metric.eball x R, ∃ c : ℝ → M,
      ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,E) ∞ c (Icc 0 1) ∧ c 0 = x ∧ c 1 = y ∧
        pathELength 𝓘(ℝ,E) c 0 1 = edist x y)
    (o : IsOpen U) (hx : x ∈ U) :
    ∃ r, 0 < r ∧ r ≤ R ∧ Metric.eball x r ⊆ U := by
  obtain ⟨ε, hε, sub⟩ := ((Distance.distance (M := M) (E := E)).2 U).mp o x hx
  refine ⟨min (ENNReal.ofReal ε) R, lt_min (ENNReal.ofReal_pos.mpr hε) hr, min_le_right _ _,
    fun y hy => ?_⟩
  obtain ⟨c, sm, h, k, len⟩ := paths y (Metric.eball_subset_eball (min_le_right _ _) hy)
  apply sub y
  rw [agrees sm h k len, edist_comm]
  exact (Metric.mem_eball.mp hy).trans_le (min_le_left _ _)

end Arche.Lessons.Astra.GeoManifoldsPSurfacesOnTrust1.MetricBalls
