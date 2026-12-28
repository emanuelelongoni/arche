import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1.Crossings

set_option autoImplicit false
namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1.Nudge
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

/-- Only the individual regularity and finiteness conditions are needed
for the push. In particular we need no restrictions on a drawing's own crossings. -/
structure Drawing (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] where
  corners : Set M
  edges : Set (Set M)
  fc : corners.Finite
  fe : edges.Finite
  arcs : ∀ A ∈ edges, Arc I A

namespace Drawing

variable (D : Drawing I M)

def parts := ((fun x : M => (({x} : Set M),(0 : ℕ))) '' D.corners) ∪
  ((fun A => (A,1)) '' D.edges)

lemma finite : D.parts.Finite := (D.fc.image _).union (D.fe.image _)

lemma edge {A} (h : A ∈ D.edges) : (A,1) ∈ D.parts := .inr ⟨_,h,rfl⟩
lemma corner {p} (h : p ∈ D.corners) : ({p},0) ∈ D.parts := .inl ⟨_,h,rfl⟩

lemma pieces (dim : Module.finrank ℝ E = 2) : ∀ i ∈ D.parts, Piece I i.1 i.2 := by
  rintro _ (⟨p,hp,rfl⟩|⟨A,ha,rfl⟩)
  · exact ⟨Nat.zero_le _,isCompact_singleton,_,point dim p,Subset.rfl⟩
  · exact piece dim (D.arcs A ha)

def lines : Set M := D.corners ∪ ⋃ A ∈ D.edges, A

lemma covered {x} (hx : x ∈ D.lines) : ∃ i ∈ D.parts, x ∈ i.1 := by
  rcases hx with h|h
  · exact ⟨_,D.corner h,rfl⟩
  obtain ⟨A,hA,hx⟩ := mem_iUnion₂.mp h
  exact ⟨_,D.edge hA,hx⟩

end Drawing

def Position (I : ModelWithCorners ℝ E H) (h : M → M) (D D' : Drawing I M) :=
  (∀ p ∈ D'.corners, h p ∉ D.lines) ∧ (∀ p ∈ D.corners, p ∉ h '' D'.lines) ∧
  (h '' D'.lines ∩ D.lines).Finite ∧
  ∀ A ∈ D'.edges, ∀ B ∈ D.edges, (h '' A ∩ B).Nonempty → Cross I h A B

variable {h : Params n → M → M} {r : ℝ}

theorem position (hh : ContMDiff (𝓘(ℝ, Params n).prod I) I ∞ (fun z : Params n × M => h z.1 z.2))
    (hr : 0 < r) (sub : ∀ s ∈ Metric.ball (0 : Params n) r, ∀ p,
      Surjective (mfderiv 𝓘(ℝ, Params n) I (fun t => h t p) s))
    (dim : Module.finrank ℝ E = 2) (D D' : Drawing I M) :
    ∀ᵐ s ∂volume, s ∈ Metric.ball (0 : Params n) r → Position I (h s) D D' := by
  have ae : ∀ᵐ s ∂volume, ∀ i ∈ D'.parts, ∀ j ∈ D.parts,
      s ∈ Metric.ball (0 : Params n) r → GoodPair I (h s) i.1 j.1 i.2 j.2 :=
    (ae_ball_iff D'.finite.countable).mpr fun i hi =>
      (ae_ball_iff D.finite.countable).mpr fun j hj =>
        pair_good hh hr sub (D'.pieces dim i hi) (D.pieces dim j hj)
  filter_upwards [ae] with s good
  intro hs
  refine ⟨fun p hp e => ?_,fun p hp e => ?_,?_,fun A ha B hb ne =>
    ((good _ (D'.edge ha) _ (D.edge hb) hs).2 ne).2.2⟩
  · obtain ⟨j,hj,hp'⟩ := D.covered e
    exact Nat.zero_ne_one ((good _ (D'.corner hp) j hj hs).2 ⟨_,⟨p,rfl,rfl⟩,hp'⟩).1
  · obtain ⟨x,hx,rfl⟩ := e
    obtain ⟨i,hi,hx'⟩ := D'.covered hx
    exact Nat.zero_ne_one ((good i hi _ (D.corner hp) hs).2 ⟨_,⟨x,hx',rfl⟩,rfl⟩).2.1
  · refine (D'.finite.biUnion fun i hi => D.finite.biUnion fun j hj =>
      (good i hi j hj hs).1).subset ?_
    rintro _ ⟨⟨p,hp,rfl⟩,hq⟩
    obtain ⟨i,hi,hp'⟩ := D'.covered hp
    obtain ⟨j,hj,hq'⟩ := D.covered hq
    exact mem_iUnion₂.mpr ⟨i,hi,mem_iUnion₂.mpr ⟨j,hj,⟨p,hp',rfl⟩,hq'⟩⟩

structure Family (I : ModelWithCorners ℝ E H) (h : Params n → M → M) (r : ℝ) : Prop where
  pos : 0 < r
  smooth : ContMDiff (𝓘(ℝ, Params n).prod I) I ∞ (fun z : Params n × M => h z.1 z.2)
  start : ∀ p, h 0 p = p
  diffeos : ∀ s, ∃ d : Diffeomorph I I M M ∞, ⇑d = h s
  full : ∀ s ∈ Metric.ball (0 : Params n) r, ∀ p,
    Surjective (mfderiv 𝓘(ℝ, Params n) I (fun t => h t p) s)

theorem family (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [IsManifold I 1 M] [I.Boundaryless] :
    ∃ n : ℕ, ∃ h : Params n → M → M, ∃ r : ℝ, Family I h r := by
  obtain ⟨n,X,hX,hs⟩ := spanning (M := M) I
  let l := List.finRange n
  have sm := smooth_move X hX l
  obtain ⟨r,hr,h⟩ := radius sm (onto X hX hs)
  exact ⟨n,move X l,r,hr,sm,fun p => at_zero X hX p l _ (fun _ _ => rfl),diffeo X hX l,h⟩

theorem isotopy (hh : Family I h r) (s : Params n) :
    ContMDiff (𝓘(ℝ).prod I) I ∞ (fun z : ℝ × M => h (z.1 • s) z.2) := by
  have c : ContMDiff 𝓘(ℝ) 𝓘(ℝ, Params n) ∞ (fun t : ℝ => t • s) :=
    (contDiff_id.smul contDiff_const).contMDiff
  exact hh.smooth.comp ((c.comp contMDiff_fst).prodMk contMDiff_snd)

universe v w z

theorem certificate (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [IsManifold I 1 M] [I.Boundaryless] :
    ∃ n : ℕ, ∃ h : Params n → M → M, ∃ r : ℝ, Family I h r ∧
    (∀ {V : Type v} {K : Type w} {P : Type z} [NormedAddCommGroup V] [NormedSpace ℝ V]
      [FiniteDimensional ℝ V] [TopologicalSpace K] [TopologicalSpace P] [ChartedSpace K P]
      {J : ModelWithCorners ℝ V K} [IsManifold J ∞ P] [J.Boundaryless] [SecondCountableTopology P]
      {f : P → M}, ContMDiff J I ∞ f → ∀ {Z : Set M} {k c : ℕ},
        IsSubmanifold I k c Z → Generic I h r J f Z) ∧
    (Module.finrank ℝ E = 2 → ∀ D D' : Drawing I M,
      ∀ᵐ s ∂volume, s ∈ Metric.ball (0 : Params n) r → Position I (h s) D D') ∧
    (∀ O : Set (M × M), IsOpen O → (∀ p, (p,p) ∈ O) →
      ∃ ε : ℝ, 0 < ε ∧ ∀ s ∈ Metric.ball (0 : Params n) ε, ∀ p, (p,h s p) ∈ O) ∧
    ∀ s : Params n, ContMDiff (𝓘(ℝ).prod I) I ∞ (fun z : ℝ × M => h (z.1 • s) z.2) := by
  obtain ⟨n,h,r,hf⟩ := family (M := M) I
  refine ⟨n,h,r,hf,?_,position hf.smooth hf.pos hf.full,small hf.smooth.continuous hf.start,
    isotopy hf⟩
  intros
  exact generic hf.smooth hf.pos hf.full (by assumption) (by assumption)


end
end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1.Nudge
