import Arche.Lessons.Astra.GeoCurvesCurves3.Shared

/-! Identify the two actual components of the complement before computing any areas. -/

noncomputable section
namespace Arche.Lessons.Astra.GeoCurvesCurves3.Zones

open Set Metric Filter Topology
open scoped unitInterval
open Real Function MeasureTheory Bornology Arche.Lessons.SecondProofs.Curves Shared
open scoped Classical
set_option maxHeartbeats 650000
set_option linter.unusedSectionVars false

lemma part {A B : Set ℂ} (oa : IsOpen A) (ob : IsOpen B) (dis : Disjoint A B)
    (pa : IsPreconnected A) {x} (h : x ∈ A) :
    connectedComponentIn (A ∪ B) x = A := by
  refine Subset.antisymm ?_ (pa.subset_connectedComponentIn h subset_union_left)
  exact isPreconnected_connectedComponentIn.subset_left_of_subset_union oa ob dis
    (connectedComponentIn_subset _ _) ⟨x,mem_connectedComponentIn (.inl h),h⟩

lemma two {A B : Set ℂ} (oa : IsOpen A) (ob : IsOpen B) (dis : Disjoint A B)
    (pa : IsPreconnected A) (pb : IsPreconnected B) (a : A.Nonempty) (b : B.Nonempty) :
    components (A ∪ B) = {A,B} := by
  have one {x} (h : x ∈ A) := part oa ob dis pa h
  have other {x} (h : x ∈ B) : connectedComponentIn (A ∪ B) x = B := by
    rw [union_comm]; exact part ob oa dis.symm pb h
  ext S
  constructor
  · rintro ⟨x,h,rfl⟩
    exact h.elim (fun h => .inl (one h)) (fun h => .inr (other h))
  · rintro (rfl|rfl)
    · exact ⟨a.choose,.inl a.choose_spec,(one a.choose_spec).symm⟩
    · exact ⟨b.choose,.inr b.choose_spec,(other b.choose_spec).symm⟩

variable (F G : Axis)

lemma inside_as_image : inner F G = H F G '' ball (0:ℂ) 1 := by
  ext z
  exact ⟨fun h => ⟨_,mem_ball_zero_iff.mpr h,(H F G).apply_symm_apply z⟩,
    by rintro ⟨w,h,rfl⟩; simpa [Shared.inner,radius] using (mem_ball_zero_iff.mp h)⟩

lemma outside_as_image : outer F G = H F G '' {w | 1 < ‖w‖} := by
  ext z
  exact ⟨fun h => ⟨_,h,(H F G).apply_symm_apply z⟩,
    by rintro ⟨w,h,rfl⟩; simpa [outer,radius] using h⟩

theorem sides : components (trace (path F G))ᶜ = {inner F G,outer F G} ∧
    IsBounded (inner F G) ∧ ¬ IsBounded (outer F G) := by
  have eq : (trace (path F G))ᶜ = inner F G ∪ outer F G := by
    rw [boundary]
    ext x
    exact ne_iff_lt_or_gt
  have cr : Continuous (radius F G) := (H F G).symm.continuous.norm
  have dis : Disjoint (inner F G) (outer F G) :=
    Set.disjoint_left.mpr fun _ h g => (show radius F G _ < 1 from h).not_ge (le_of_lt g)
  have k := ((isCompact_closedBall (0:ℂ) 1).image (H F G).continuous).isBounded
  have b : IsBounded (inner F G) := by
    rw [inside_as_image]; exact k.subset (image_mono ball_subset_closedBall)
  have u : ¬ IsBounded (outer F G) := by
    intro g
    obtain ⟨R,hR⟩ := (k.union g).exists_norm_le
    let z : ℂ := ↑(|R| + 1)
    have m : z ∈ H F G '' closedBall (0:ℂ) 1 ∪ outer F G := by
      rcases le_or_gt (radius F G z) 1 with l|l
      · exact .inl ⟨_,mem_closedBall_zero_iff.mpr l,(H F G).apply_symm_apply z⟩
      exact .inr l
    have := hR z m
    rw [show z = ↑(|R|+1) from rfl,Complex.norm_real,Real.norm_of_nonneg (by positivity)] at this
    linarith [le_abs_self R]
  rw [eq]
  refine ⟨two (isOpen_lt cr continuous_const) (isOpen_lt continuous_const cr) dis ?_ ?_ ?_ ?_,b,u⟩
  · rw [inside_as_image]
    exact (convex_ball (0:ℂ) 1).isPreconnected.image _ (H F G).continuous.continuousOn
  · rw [outside_as_image]
    exact (outside_preconnected 1 zero_le_one).image _ (H F G).continuous.continuousOn
  · rw [inside_as_image]
    exact ⟨_,0,mem_ball_self zero_lt_one,rfl⟩
  · exact Set.ne_empty_iff_nonempty.mp fun e => u (e.symm ▸ isBounded_empty)

end Arche.Lessons.Astra.GeoCurvesCurves3.Zones
