import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1.Nudge

set_option autoImplicit false
namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1.Common
noncomputable section

set_option linter.unusedSectionVars false
open Set Filter Function MeasureTheory
open scoped Manifold ContDiff Topology
open Arche.Lessons.Manifolds Arche.Lessons.Manifolds.ChartFields

universe u
variable {E : Type u} {H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [IsManifold I 1 M] [I.Boundaryless] [T2Space M]
  [CompactSpace M] {n : ℕ}

open Fields Arcs Push Crossings Submanifolds Transversal
variable [SecondCountableTopology M]

open Nudge

def moves (d : Diffeomorph I I M M ∞) (D : Drawing I M) : Drawing I M where
  corners := d '' D.corners
  edges := image d '' D.edges
  fc := D.fc.image _
  fe := D.fe.image _
  arcs := by rintro _ ⟨A,hA,rfl⟩; exact (D.arcs A hA).image d

def combine (A B : Drawing I M) : Drawing I M where
  corners := A.corners ∪ B.corners
  edges := A.edges ∪ B.edges
  fc := A.fc.union B.fc
  fe := A.fe.union B.fe
  arcs := fun e he => he.elim (A.arcs e) (B.arcs e)

def FiniteMeets (D : Drawing I M) :=
  D.edges.Pairwise (fun A B => (A ∩ B).Finite)

def Refines (Q D : Drawing I M) :=
  D.corners ⊆ Q.corners ∧ ∀ A ∈ D.edges, ∃ E ⊆ Q.edges, ⋃₀ E = A

lemma on_lines {D : Drawing I M} {A : Set M} (h : A ∈ D.edges) : A ⊆ D.lines :=
  fun _ hx => .inr (mem_iUnion₂.mpr ⟨A,h,hx⟩)

lemma compatible {D D' : Drawing I M} (a : FiniteMeets D) (b : FiniteMeets D')
    (d : Diffeomorph I I M M ∞) (h : Position I d D D') :
    FiniteMeets (combine D (moves d D')) := by
  have cross (A) (ha : A ∈ D.edges) (B) (hb : B ∈ D'.edges) :
      (d '' B ∩ A).Finite :=
    h.2.2.1.subset (inter_subset_inter (image_mono (on_lines hb)) (on_lines ha))
  rintro A (ha|⟨A,ha,rfl⟩) B (hb|⟨B,hb,rfl⟩) ne
  · exact a ha hb ne
  · rw [inter_comm]; exact cross A ha B hb
  · exact cross B hb A ha
  · rw [← image_inter (show Injective (⇑d) from d.injective)]
    exact (b ha hb (fun e => ne (by rw [e]))).image d

/-- R can specify all the conclusions about the resulting net, including
the chart strips and the homeomorphic characteristic discs. The only
geometric input is top.drawings.strips (a) for finite families. -/
theorem certificate (dim : Module.finrank ℝ E = 2)
    (R : Drawing I M → Prop)
    (strips : ∀ D : Drawing I M, FiniteMeets D → ∃ Q, R Q ∧ Refines Q D)
    (D D' : Drawing I M) (a : FiniteMeets D) (b : FiniteMeets D')
    (O : Set (M × M)) (ho : IsOpen O) (hd : ∀ p : M, (p,p) ∈ O) :
    ∃ (d : Diffeomorph I I M M ∞) (Q : Drawing I M), R Q ∧
      (∀ p, (p,d p) ∈ O) ∧ Refines Q D ∧ Refines Q (moves d D') ∧
      (moves d D').corners.ncard = D'.corners.ncard ∧
      (moves d D').edges.ncard = D'.edges.ncard ∧
      (∀ faces : Set (Set M), (image d '' faces).ncard = faces.ncard) ∧
      ∃ g : ℝ → M → M, ContMDiff (𝓘(ℝ).prod I) I ∞ (fun z : ℝ × M => g z.1 z.2) ∧
        g 0 = id ∧ g 1 = ⇑d ∧ ∀ t, ∃ f : Diffeomorph I I M M ∞, ⇑f = g t := by
  obtain ⟨n,h,r,hf⟩ := family (M := M) I
  obtain ⟨ε,he,near⟩ := small hf.smooth.continuous hf.start O ho hd
  have ae := position hf.smooth hf.pos hf.full dim D D'
  have nz : volume (Metric.ball (0 : Params n) (min r ε)) ≠ 0 :=
    (Metric.isOpen_ball.measure_pos volume ⟨0,Metric.mem_ball_self (lt_min hf.pos he)⟩).ne'
  obtain ⟨s,hs,good⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae nz (ae_restrict_of_ae ae)
  obtain ⟨d,hd'⟩ := hf.diffeos s
  obtain ⟨Q,hq,hc,hl⟩ := strips _ (compatible a b d (by
    rw [hd']; exact good (Metric.ball_subset_ball (min_le_left r ε) hs)))
  refine ⟨d,Q,hq,?_,⟨subset_union_left.trans hc,fun A ha => hl A (.inl ha)⟩,
    ⟨subset_union_right.trans hc,fun A ha => hl A (.inr ha)⟩,
    ncard_image_of_injective _ d.injective,ncard_image_of_injective _ d.injective.image_injective,
    fun _ => ncard_image_of_injective _ d.injective.image_injective,
    fun t => h (t • s),isotopy hf s,?_,?_,fun t => hf.diffeos _⟩
  · rw [hd']; exact near s (Metric.ball_subset_ball (min_le_right r ε) hs)
  · simp only [zero_smul]; exact funext hf.start
  · simp only [one_smul,hd']


end
end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1.Common
