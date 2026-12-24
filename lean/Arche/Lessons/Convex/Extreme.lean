import Mathlib
import Arche.Lessons.Convex.Separation

open Set Topology
open scoped RealInnerProductSpace
namespace Arche.Lessons.Convex.Extreme

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

def corners (C : Set E) : Set E :=
  {e | e ∈ C ∧ ∀ x ∈ C, ∀ y ∈ C, (2:ℝ) • e = x + y → x = e ∧ y = e}

-- Step 1
lemma face {C : Set E} (f : E →ₗ[ℝ] ℝ) (c : ℝ) (h : ∀ y ∈ C, f y ≤ c) :
    corners (C ∩ {y | f y = c}) ⊆ corners C := by
  rintro e ⟨⟨he, heq⟩, ex⟩
  change f e = c at heq
  refine ⟨he, fun x hx y hy eq => ?_⟩
  have t := congrArg f eq
  rw [map_smul, map_add, smul_eq_mul, heq] at t
  exact ex x ⟨hx, show f x = c by linarith [h x hx, h y hy]⟩
    y ⟨hy, show f y = c by linarith [h x hx, h y hy]⟩ eq

section Euclidean
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

omit [FiniteDimensional ℝ H] in
private lemma endpoint {D : Set H} (hc : IsCompact D) (hz : (0:H) ∈ D)
    (v : H) (hv : v ≠ 0) :
    ∃ a : ℝ, 0 ≤ a ∧ a • v ∈ D ∧ a • v ∉ interior D := by
  let L := LinearMap.toSpanSingleton ℝ H v
  have emb : IsClosedEmbedding L := LinearMap.isClosedEmbedding_of_injective
    (LinearMap.ker_eq_bot.mpr (smul_left_injective ℝ hv))
  have z : (0:ℝ) ∈ L ⁻¹' D := by simpa using hz
  obtain ⟨a,ha,hm⟩ := (emb.isCompact_preimage hc).exists_isMaxOn ⟨0,z⟩ continuousOn_id
  refine ⟨a, hm z, ha, fun hi => ?_⟩
  have loc := hm.isLocalMax (emb.continuous.continuousAt.preimage_mem_nhds
    (mem_interior_iff_mem_nhds.mp (show L a ∈ interior D from hi)))
  simpa using loc.deriv_eq_zero

private lemma spanHull (C : Set H) (hc : IsCompact C) (cv : Convex ℝ C)
    (V : Submodule ℝ H) (bound : ∀ y ∈ C, ∀ z ∈ C, y - z ∈ V) :
    C ⊆ convexHull ℝ (corners C) := by
  induction V using WellFounded.induction
    (measure (fun W : Submodule ℝ H => Module.finrank ℝ W)).wf generalizing C with
  | h V ih =>
    intro x hx
    by_cases zero : V = ⊥
    · have eq (y) (hy : y ∈ C) : y = x := sub_eq_zero.mp (by
        simpa [zero] using bound y hy x hx)
      exact subset_convexHull ℝ _ ⟨hx, fun y hy z hz _ => ⟨eq y hy, eq z hz⟩⟩
    let D : Set V := (fun w : V => x + (w:H)) ⁻¹' C
    have dc : IsCompact D := V.isClosed_of_finiteDimensional.isClosedEmbedding_subtypeVal.isCompact_preimage
      ((Homeomorph.addLeft x).isClosedEmbedding.isCompact_preimage hc)
    have dv : Convex ℝ D := (cv.translate_preimage_right x).linear_preimage V.subtype
    have dz : (0:V) ∈ D := by simp [D,hx]
    -- Step 2. Restrict the support equation to the current directions.
    have boundary (w : V) (hw : w ∈ D) (hi : w ∉ interior D) :
        x + (w:H) ∈ convexHull ℝ (corners C) := by
      obtain ⟨u,hu,hs⟩ := Separation.support dc.isClosed dv hw hi
      let f := (innerSL ℝ (u:H)).toLinearMap
      let c := f (x + (w:H))
      have le (y) (hy : y ∈ C) : f y ≤ c := by
        let t : V := ⟨y-x,bound y hy x hx⟩
        have ht : t ∈ D := by simpa [D,t,add_sub_cancel] using hy
        have h : f (y-x) ≤ f (w:H) := hs t ht
        rw [map_sub] at h
        unfold c
        rw [map_add]
        linarith
      let F := C ∩ {y | f y = c}
      have fc : IsCompact F := hc.inter_right (isClosed_eq (innerSL ℝ (u:H)).continuous
        (continuous_const (y := c)))
      have fv : Convex ℝ F := cv.inter (convex_hyperplane f.isLinear c)
      have small : V ⊓ LinearMap.ker f < V := by
        refine lt_iff_le_not_ge.mpr ⟨inf_le_left, fun h => ?_⟩
        have bad : f (u:H) = 0 := (h u.property).2
        exact (real_inner_self_pos.mpr (show (u:H) ≠ 0 from
          fun e => hu (Subtype.ext e))).ne' bad
      have fb : ∀ y ∈ F, ∀ z ∈ F, y - z ∈ V ⊓ LinearMap.ker f := by
        rintro y ⟨hy,ey⟩ z ⟨hz,ez⟩
        refine ⟨bound y hy z hz, LinearMap.mem_ker.mpr ?_⟩
        rw [map_sub, show f y = c from ey, show f z = c from ez, sub_self]
      exact convexHull_mono (face f c le)
        (ih _ (Submodule.finrank_lt_finrank_of_lt small) F fc fv fb ⟨hw,rfl⟩)
    -- Step 3. Use both rays of a line through the origin in D.
    by_cases hi : (0:V) ∈ interior D
    · have : Nontrivial V := Submodule.nontrivial_iff_ne_bot.mpr zero
      obtain ⟨t,nt⟩ := exists_ne (0:V)
      obtain ⟨a,ha,ma,ia⟩ := endpoint dc dz t nt
      obtain ⟨b,hb,mb,ib⟩ := endpoint dc dz (-t) (neg_ne_zero.mpr nt)
      have pos : 0 < a+b := by
        have : a ≠ 0 := fun h => ia (by simpa [h] using hi)
        exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne ha (Ne.symm this)) hb
      have h := convex_convexHull ℝ (corners C) (boundary _ ma ia) (boundary _ mb ib)
        (div_nonneg hb pos.le) (div_nonneg ha pos.le)
        (by rw [← add_div, add_comm b, div_self pos.ne'])
      convert h using 1
      simp only [Submodule.coe_smul_of_tower, Submodule.coe_neg]
      apply (smul_right_injective H (show a+b ≠ 0 from pos.ne'))
      dsimp only
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ pos.ne', mul_div_cancel₀ _ pos.ne']
      module
    · simpa using boundary 0 dz hi

end Euclidean

/-- geo.convex.extreme.proof. Transport the midpoint criterion to Euclidean coordinates. -/
theorem extreme {A : Type*} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
    [T2Space A] [Module ℝ A] [ContinuousSMul ℝ A] [FiniteDimensional ℝ A]
    {C : Set A} (hc : IsCompact C) (cv : Convex ℝ C) :
    C = convexHull ℝ (corners C) := by
  refine Subset.antisymm ?_ (convexHull_min (fun _ h => h.1) cv)
  let e := toEuclidean (E := A)
  have h := spanHull _ (hc.image e.continuous) (cv.linear_image e.toLinearEquiv.toLinearMap)
    ⊤ (by simp)
  have back : e.symm '' corners (e '' C) ⊆ corners C := by
    rintro _ ⟨_,⟨⟨x,hx,rfl⟩,ex⟩,rfl⟩
    rw [e.symm_apply_apply]
    refine ⟨hx, fun y hy z hz eq => ?_⟩
    have p := ex _ (mem_image_of_mem e hy) _ (mem_image_of_mem e hz)
      (by rw [← map_smul, eq, map_add])
    exact ⟨e.injective p.1,e.injective p.2⟩
  intro x hx
  apply convexHull_mono back
  rw [show e.symm '' corners (e '' C) = e.symm.toLinearEquiv.toLinearMap '' corners (e '' C) from rfl,
    ← LinearMap.image_convexHull]
  exact ⟨e x,h (mem_image_of_mem e hx),e.symm_apply_apply x⟩

end Arche.Lessons.Convex.Extreme
