import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.MatchEdges
import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Strips
import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Subarcs

/-! The closed strip in surface coordinates. Keep track both of its actual topological boundary and of the four parameter intervals, including degenerate ones. -/

noncomputable section
namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.SheetDisc

open Set Metric Filter Topology
open scoped Classical Manifold ContDiff RealInnerProductSpace
open Function Arche.Lessons.Manifolds Arche.Lessons.Manifolds.ChartFields
open Curves MatchEdges Shared Windows RadialCells Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1
set_option linter.unusedSectionVars false
set_option maxHeartbeats 950000


lemma gap (s : Band) : Strips.Gap s.a s.b s.l s.u := ⟨s.ab,s.cl,s.cu,s.gap⟩

abbrev flat := Complex.equivRealProdCLM.symm.toHomeomorph

lemma outline (s : Band) : flat '' Strips.strip s.a s.b s.l s.u = s.region := by
  ext z
  exact ⟨by rintro ⟨x,h,rfl⟩; exact h,fun h => ⟨(z.re,z.im),h,rfl⟩⟩
lemma middle (s : Band) : flat '' Strips.face s.a s.b s.l s.u = s.inside := by
  ext z
  exact ⟨by rintro ⟨x,h,rfl⟩; exact h,fun h => ⟨(z.re,z.im),h,rfl⟩⟩

lemma region_disc (s : Band) :
    ∃ e : Disc ℂ ≃ₜ s.region, ∀ z, (e z).val ∈ s.inside ↔ ‖z.val‖ < 1 := by
  obtain ⟨_,e,h⟩ := Strips.disc (gap s)
  exact ⟨(e.trans (flat.image _)).trans (Homeomorph.setCongr (outline s)),h⟩

lemma reach (s : Band) : closure s.inside = s.region := by
  rw [← middle,← flat.image_closure,Strips.closed_face (gap s),outline]

lemma compact (s : Band) : IsCompact s.region := by
  obtain ⟨e,_⟩ := region_disc s
  exact isCompact_iff_compactSpace.mpr (e.compactSpace)

lemma belongs (s : Band) : s.inside ⊆ s.region :=
  fun _ h => ⟨Ioo_subset_Icc_self h.1,Ioo_subset_Icc_self h.2⟩

lemma rim (s : Band) {z} (hz : z ∈ s.rim) :
    ∃ j t, t ∈ Icc (s.lo j) (s.hi j) ∧ s.pt j t = z := by
  obtain ⟨⟨⟨a,b⟩,⟨l,u⟩⟩,h⟩ := hz
  rcases a.eq_or_lt with e|a'
  · refine ⟨3,-z.im,⟨neg_le_neg (e.symm ▸ u),neg_le_neg (e.symm ▸ l)⟩,?_⟩
    exact Complex.ext e (neg_neg _)
  rcases b.eq_or_lt with e|b'
  · refine ⟨1,z.im,⟨show s.l s.b ≤ _ by rwa [← e],show _ ≤ s.u s.b by rwa [← e]⟩,Complex.ext e.symm rfl⟩
  rcases l.eq_or_lt with e|l'
  · exact ⟨0,z.re,⟨a,b⟩,Complex.ext rfl e⟩
  rcases u.eq_or_lt with e|u'
  · refine ⟨2,-z.re,⟨neg_le_neg b,neg_le_neg a⟩,Complex.ext (neg_neg _) ?_⟩
    change s.u (- - z.re) = z.im
    rw [neg_neg,e]
  exact (h ⟨⟨a',b'⟩,l',u'⟩).elim

variable {M : Type} [TopologicalSpace M] [ChartedSpace Plane M] [T2Space M] (T : Sheet M)

def rimSet := T.c.symm '' T.s.rim

lemma loc {x : M} (h : x ∈ T.closed) : x ∈ T.c.source ∧ T.c x ∈ T.s.region := by
  obtain ⟨z,hz,rfl⟩ := h
  exact ⟨mem_source _ (T.target hz),by rwa [right_inv _ (T.target hz)]⟩

lemma closure_eq : closure T.interior = T.closed := by
  have c := T.c.symm.contMDiffOn.continuousOn.mono T.target
  refine Subset.antisymm (closure_minimal (image_mono (belongs _))
    ((compact _).image_of_continuousOn c).isClosed) ?_
  rintro _ ⟨z,hz,rfl⟩
  have zc : z ∈ closure T.s.inside := (reach _).symm.subset hz
  exact (T.c.symm.contMDiffOn.continuousOn.continuousAt
    (T.c.open_target.mem_nhds (T.target hz))).continuousWithinAt.mem_closure_image zc

lemma conn : IsPreconnected T.interior := by
  have h : IsPreconnected T.s.inside := by
    rw [← middle]
    exact (Strips.connected (gap T.s)).image _ flat.continuous.continuousOn
  exact h.image _ (T.c.symm.contMDiffOn.continuousOn.mono ((belongs _).trans T.target))

lemma interior_iff {z} (hz : z ∈ T.s.region) : T.c.symm z ∈ T.interior ↔ z ∈ T.s.inside := by
  refine ⟨?_,fun h => ⟨_,h,rfl⟩⟩
  rintro ⟨w,hw,e⟩
  exact T.c.symm.injOn (T.target (belongs _ hw)) (T.target hz) e ▸ hw

lemma bd : border T.interior = rimSet T := by
  unfold border
  rw [closure_eq]
  ext x
  constructor
  · rintro ⟨⟨z,hz,rfl⟩,h⟩
    exact ⟨_,⟨hz,mt (interior_iff T hz).mpr h⟩,rfl⟩
  · rintro ⟨z,⟨hz,ho⟩,rfl⟩
    exact ⟨⟨_,hz,rfl⟩,mt (interior_iff T hz).mp ho⟩

lemma disc :
    ∃ e : Disc ℂ ≃ₜ closure T.interior, ∀ z, (e z).val ∈ T.interior ↔ ‖z.val‖ < 1 := by
  obtain ⟨e,he⟩ := region_disc T.s
  obtain ⟨u,hu⟩ := Subarcs.parametrize (compact T.s)
    (T.c.symm.contMDiffOn.continuousOn.mono T.target) (T.c.symm.injOn.mono T.target)
  refine ⟨(e.trans u).trans (Homeomorph.setCongr (closure_eq T).symm),fun z => ?_⟩
  change (u (e z)).val ∈ T.interior ↔ _
  rw [hu,interior_iff T (e z).2,he]

lemma radial : Nonempty (Radial T.interior) := by
  obtain ⟨e,h⟩ := disc T
  exact of_disc e h 1 norm_one

lemma edge_sub (p : T.s.Segment) : T.edge p ⊆ rimSet T := by
  rintro _ ⟨t,ht,rfl⟩
  exact ⟨_,p.on_rim ht,rfl⟩

lemma edge_cont [IsManifold (𝓡 2) ∞ M] [IsManifold (𝓡 2) 1 M] (p : T.s.Segment) : ContinuousOn (T.trace p) p.dom :=
  T.c.symm.contMDiffOn.continuousOn.comp p.cont fun _ h => T.at_edge h

end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.SheetDisc
