import Arche.Lessons.ManifoldForms.Boundary

/-! The boundary of a manifold of dimension `m` is a manifold of dimension `m - 1`: the charts are
the coordinates `x_2, …, x_m`. `geo.manifolds.stokes` says this in its definitions. -/

set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Function IsManifold
open scoped Manifold ContDiff Topology
namespace Arche.Lessons.ManifoldForms.Edge
open Charts Integral HalfSpace Boundary

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (J n) ∞ M]

/-- The map `y ↦ (0, y)`. -/
def edgeL : E n →L[ℝ] E (n + 1) :=
  (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (Fin.cons 0 fun i : Fin n => (EuclideanSpace.proj i : E n →L[ℝ] ℝ)))

lemma edgeL_apply (y : E n) : edgeL y = edge y.ofLp := by
  ext i; refine Fin.cases rfl (fun j => rfl) i

lemma edge_R (y : E n) : edge y.ofLp ∈ R n := mem_R.2 le_rfl

section chart
variable {φ : OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1))} (hφ : φ ∈ maximalAtlas (J n) ∞ M)
include hφ

lemma symm_bd {y : E n} (hy : edge y.ofLp ∈ (φ.extend (J n)).target) :
    (φ.extend (J n)).symm (edge y.ofLp) ∈ (J n).boundary M := by
  rw [mem_bd hφ (symm_mem hy), rightInv hy]; rfl

lemma ext_edge {p : M} (hp : p ∈ φ.source) (hb : p ∈ (J n).boundary M) :
    edge (tail (φ.extend (J n) p)).ofLp = φ.extend (J n) p := edge_tail ((mem_bd hφ hp).1 hb)

open Classical in
/-- The chart of the boundary that a chart of `M` gives. -/
def chart (p0 : (J n).boundary M) : OpenPartialHomeomorph ((J n).boundary M) (E n) where
  toFun p := tail (φ.extend (J n) p.1)
  invFun y := if hy : edge y.ofLp ∈ (φ.extend (J n)).target then ⟨_, symm_bd hφ hy⟩ else p0
  source := Subtype.val ⁻¹' φ.source
  target := (fun y : E n => edge y.ofLp) ⁻¹' (φ.extend (J n)).target
  map_source' p hp := by
    change edge (tail (φ.extend (J n) p.1)).ofLp ∈ (φ.extend (J n)).target
    rw [ext_edge hφ hp p.2]; exact image_mem hp
  map_target' y hy := by
    rw [dite_eq_left (show edge y.ofLp ∈ (φ.extend (J n)).target from hy)]; exact symm_mem hy
  left_inv' p hp := by
    have h := ext_edge hφ hp p.2
    have h1 : edge (tail (φ.extend (J n) p.1)).ofLp ∈ (φ.extend (J n)).target := by rw [h]; exact image_mem hp
    rw [dite_eq_left h1]
    refine Subtype.ext ?_
    change (φ.extend (J n)).symm (edge (tail (φ.extend (J n) p.1)).ofLp) = p.1
    rw [h, leftInv hp]
  right_inv' y hy := by
    rw [dite_eq_left (show edge y.ofLp ∈ (φ.extend (J n)).target from hy)]
    change tail (φ.extend (J n) ((φ.extend (J n)).symm (edge y.ofLp))) = y
    rw [rightInv hy, tail_edge]
  open_source := φ.open_source.preimage continuous_subtypeVal
  open_target := by
    have : (fun y : E n => edge y.ofLp) ⁻¹' (φ.extend (J n)).target =
        (fun y : E n => (J n).symm (edge y.ofLp)) ⁻¹' φ.target := by
      ext y
      change edge y.ofLp ∈ (φ.extend (J n)).target ↔ _
      rw [φ.extend_target]
      exact ⟨fun h => h.1, fun h => ⟨h, edge_R y⟩⟩
    rw [this]
    exact φ.open_target.preimage ((J n).continuous_symm.comp edge_cont)
  continuousOn_toFun := tail.continuous.comp_continuousOn
    ((by simpa using φ.continuousOn_extend (I := J n) : ContinuousOn (φ.extend (J n)) φ.source).comp
      continuous_subtypeVal.continuousOn fun p hp => hp)
  continuousOn_invFun := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    refine ContinuousOn.congr (f := fun y : E n => (φ.extend (J n)).symm (edge y.ofLp)) ?_ fun y hy => ?_
    · exact (φ.continuousOn_extend_symm (I := J n)).comp edge_cont.continuousOn fun y hy => hy
    · rw [comp_apply, dite_eq_left (show edge y.ofLp ∈ (φ.extend (J n)).target from hy)]

open Classical in
lemma chart_symm (p0 : (J n).boundary M) {y : E n} (hy : edge y.ofLp ∈ (φ.extend (J n)).target) :
    ((chart hφ p0).symm y).1 = (φ.extend (J n)).symm (edge y.ofLp) := by
  have : (chart hφ p0).symm y = ⟨_, symm_bd hφ hy⟩ := dite_eq_left hy
  rw [this]
end chart

/-- The charts of the boundary. -/
instance charted : ChartedSpace (E n) ((J n).boundary M) where
  atlas := range fun p : (J n).boundary M => chart (chart_mem_maximalAtlas p.1) p
  chartAt p := chart (chart_mem_maximalAtlas p.1) p
  mem_chart_source p := mem_chart_source (EuclideanHalfSpace (n + 1)) p.1
  chart_mem_atlas p := ⟨p, rfl⟩

instance : IsManifold (𝓡 n) ∞ ((J n).boundary M) := by
  refine isManifold_of_contDiffOn _ _ _ ?_
  rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩ y ⟨hy, -⟩
  set φ := chartAt (EuclideanHalfSpace (n + 1)) p.1
  set ψ := chartAt (EuclideanHalfSpace (n + 1)) q.1
  have hφ : φ ∈ maximalAtlas (J n) ∞ M := chart_mem_maximalAtlas p.1
  have hψ : ψ ∈ maximalAtlas (J n) ∞ M := chart_mem_maximalAtlas q.1
  have h1 : edge y.ofLp ∈ (φ.extend (J n)).target := hy.1
  have h2 : (φ.extend (J n)).symm (edge y.ofLp) ∈ ψ.source := by
    have : ((chart hφ p).symm y).1 ∈ ψ.source := hy.2
    rwa [chart_symm hφ p h1] at this
  have g := loc_smooth (f := id) contMDiff_id hφ hψ (symm_mem h1) h2
  rw [rightInv h1, ← edgeL_apply] at g
  have g1 := tail.contDiff.contDiffAt.comp_contDiffWithinAt y
    (g.comp (s := univ) y edgeL.contDiff.contDiffWithinAt fun z _ => by rw [edgeL_apply]; exact edge_R z)
  refine (g1.mono (subset_univ _)).congr_of_eventuallyEq_of_mem ?_ ⟨hy, mem_range_self (f := (𝓡 n)) y⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  have h3 : edge z.ofLp ∈ (φ.extend (J n)).target := hz.1.1
  change tail (ψ.extend (J n) ((chart hφ p).symm z).1) = tail (ψ.extend (J n) ((φ.extend (J n)).symm (edgeL z)))
  rw [chart_symm hφ p h3, edgeL_apply]

lemma symm_smooth {φ : OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1))}
    (hφ : φ ∈ maximalAtlas (J n) ∞ M) {p : M} (hp : p ∈ φ.source) :
    ContMDiffWithinAt 𝓘(ℝ, E (n + 1)) (J n) ∞ (φ.extend (J n)).symm (range (J n)) (φ.extend (J n) p) := by
  have h := contMDiffOn_extend_symm hφ (φ.extend (J n) p) ⟨φ p, φ.map_source hp, rfl⟩
  exact h.mono_of_mem_nhdsWithin (φ.extend_image_target_mem_nhds hp)

lemma incl_smooth : ContMDiff (𝓡 n) (J n) ∞ (Subtype.val : (J n).boundary M → M) := by
  intro p
  obtain ⟨φ, hφ', hφ⟩ : ∃ φ, φ = chartAt (EuclideanHalfSpace (n + 1)) p.1 ∧ φ ∈ maximalAtlas (J n) ∞ M :=
    ⟨_, rfl, chart_mem_maximalAtlas p.1⟩
  have hp : p.1 ∈ φ.source := hφ' ▸ mem_chart_source _ p.1
  have a1 : ContMDiffAt (𝓡 n) 𝓘(ℝ, E n) ∞ (fun q : (J n).boundary M => tail (φ.extend (J n) q.1)) p := by
    have h := contMDiffAt_of_mem_maximalAtlas (I := 𝓡 n) (n := ∞) (chart_mem_maximalAtlas p) (mem_chart_source (E n) p)
    rw [hφ']; exact h
  have a2 : ContMDiffAt (𝓡 n) 𝓘(ℝ, E (n + 1)) ∞
      (fun q : (J n).boundary M => edgeL (tail (φ.extend (J n) q.1))) p :=
    edgeL.contMDiff.contMDiffAt.comp p a1
  have a3 := symm_smooth hφ hp
  have e1 : edgeL (tail (φ.extend (J n) p.1)) = φ.extend (J n) p.1 := by
    rw [edgeL_apply]; exact ext_edge hφ hp p.2
  have a4 := ContMDiffWithinAt.comp_of_eq (s := univ) (t := range (J n)) a3 a2.contMDiffWithinAt
    (fun q _ => by change edgeL (tail (φ.extend (J n) q.1)) ∈ _; rw [edgeL_apply]; exact edge_R _) e1
  rw [contMDiffWithinAt_univ] at a4
  refine a4.congr_of_eventuallyEq ?_
  filter_upwards [(φ.open_source.preimage continuous_subtypeVal).mem_nhds hp] with q hq
  change q.1 = (φ.extend (J n)).symm (edgeL (tail (φ.extend (J n) q.1)))
  rw [edgeL_apply, ext_edge hφ hq q.2, leftInv hq]

lemma incl_imm (p : (J n).boundary M) :
    Injective (D (𝓡 n) (J n) (Subtype.val : (J n).boundary M → M) p) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have hφ : chartAt (EuclideanHalfSpace (n + 1)) p.1 ∈ maximalAtlas (J n) ∞ M := chart_mem_maximalAtlas p.1
  have h1 := ((chartAt (EuclideanHalfSpace (n + 1)) p.1).mdifferentiableAt_extend (one_atlas hφ)
    (mem_chart_source _ p.1)).hasMFDerivAt.comp p ((incl_smooth p).mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 := (tail.hasFDerivAt (x := (chartAt (EuclideanHalfSpace (n + 1)) p.1).extend (J n) p.1)).hasMFDerivAt.comp p h1
  have h3 : dc (𝓡 n) (chartAt (E n) p) p = tail.comp ((dc (J n) (chartAt (EuclideanHalfSpace (n + 1)) p.1) p.1).comp
      (D (𝓡 n) (J n) Subtype.val p)) := h2.mfderiv
  have h4 := DFunLike.congr_fun (ic_dc (I := 𝓡 n) (chart_mem_maximalAtlas p) (mem_chart_source _ p)) v
  rw [h3] at h4
  refine h4.symm.trans ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hv,
    map_zero, map_zero, map_zero]

/-- The boundary with these charts and the inclusion is a boundary in the sense of the certificate. -/
theorem isBoundary : IsBoundary (n := n) (Subtype.val : (J n).boundary M → M) :=
  ⟨incl_smooth, .subtypeVal, incl_imm, Subtype.range_val⟩

end Arche.Lessons.ManifoldForms.Edge
