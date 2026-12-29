import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.RimArcs
import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Assembly

/-! Step 1. Add two arcs for each successive rim and mark all exceptional points of the resulting finite family. -/

noncomputable section
namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Atlas

open Set Metric Filter Topology
open scoped Classical Manifold ContDiff RealInnerProductSpace
open Function Arche.Lessons.Manifolds Arche.Lessons.Manifolds.ChartFields
open Curves RoundCharts RimArcs Assembly Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1
set_option linter.unusedSectionVars false
set_option maxHeartbeats 950000


variable {M : Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold (𝓡 2) ∞ M] [IsManifold (𝓡 2) 1 M] [T2Space M]
variable {C : Set (Curve M)}

def Fine (C : Set (Curve M)) := C.Finite ∧
  ∀ p ∈ C, ∀ q ∈ C, p ≠ q → (p.trace ∩ q.trace).Finite

lemma add (h : Fine C) (D : Round M) (g : ∀ p ∈ C, (D.rim ∩ p.trace).Finite) :
    Fine (insert (arc D true) (insert (arc D false) C)) := by
  refine ⟨(h.1.insert _).insert _,?_⟩
  rintro p (rfl|rfl|hp) q (rfl|rfl|hq) ne
  · contradiction
  · exact common D
  · exact (g _ hq).subset (inter_subset_inter (on_rim D true) Subset.rfl)
  · rw [inter_comm]; exact common D
  · contradiction
  · exact (g _ hq).subset (inter_subset_inter (on_rim D false) Subset.rfl)
  · rw [inter_comm]; exact (g _ hp).subset (inter_subset_inter (on_rim D true) Subset.rfl)
  · rw [inter_comm]; exact (g _ hp).subset (inter_subset_inter (on_rim D false) Subset.rfl)
  · exact h.2 _ hp _ hq ne

lemma select (h : Fine C) {B : Set (Large M)} (fin : B.Finite) :
    ∃ (R : Set (Round M)) (K : Set (Curve M)), R.Finite ∧ C ⊆ K ∧ Fine K ∧
      (∀ D ∈ R, ∀ b, arc D b ∈ K) ∧ ∀ A ∈ B, ∃ D ∈ R, A.small ⊆ D.core := by
  induction B, fin using Set.Finite.induction_on with
  | empty => exact ⟨∅,C,finite_empty,Subset.rfl,h,by simp,by simp⟩
  | @insert A B _ _ ih =>
    obtain ⟨R,K,fr,s,k,a,c⟩ := ih
    obtain ⟨D,u,v⟩ := radius A k.1
    refine ⟨insert D R,_,fr.insert _,s.trans ((subset_insert _ _).trans (subset_insert _ _)),
      add k D v,?_,?_⟩
    · rintro d (rfl|hd) b
      · cases b <;> simp
      · exact .inr (.inr (a d hd b))
    · rintro w (rfl|hw)
      · exact ⟨D,mem_insert _ _,u⟩
      obtain ⟨d,m,e⟩ := c w hw
      exact ⟨d,.inr m,e⟩

lemma draw (h : Fine C) {P : Set M} (fin : P.Finite) :
    ∃ G : Sketch M, P ⊆ G.P ∧ G.C = C := by
  let marks := P ∪ (⋃ p ∈ C, p.ends) ∪
    (⋃ p ∈ C, ⋃ q ∈ C \ {p}, p.trace ∩ q.trace)
  have f : marks.Finite := (fin.union (h.1.biUnion fun p _ =>
    (finite_singleton _).insert _)).union (h.1.biUnion fun p hp =>
      (show (C \ {p}).Finite from h.1.sdiff).biUnion fun q hq => h.2 p hp q hq.1 (Ne.symm hq.2))
  refine ⟨⟨marks,C,f,h.1,fun p hp x hx => .inl (.inr (mem_iUnion₂.mpr ⟨p,hp,hx⟩)),
    fun p hp q hq ne x hx => ?_⟩,subset_union_left.trans subset_union_left,rfl⟩
  exact .inr (mem_iUnion₂.mpr ⟨p,hp,mem_iUnion₂.mpr ⟨q,⟨hq,ne.symm⟩,hx⟩⟩)

theorem build [CompactSpace M] (h : Fine C) {P : Set M} (fin : P.Finite) :
    ∃ (G : Sketch M) (n : ℕ) (D : Fin n → Round M),
      P ⊆ G.P ∧ C ⊆ G.C ∧ (∀ x, ∃ i, x ∈ (D i).core) ∧
      ∀ i b, arc (D i) b ∈ G.C := by
  obtain ⟨B,f,c⟩ := Large.finite (M := M)
  obtain ⟨R,K,fr,s,k,a,d⟩ := select h f
  obtain ⟨G,p,g⟩ := draw k fin
  let := fr.fintype
  let E := Fintype.equivFin R
  refine ⟨G,_,fun i => (E.symm i).val,p,s.trans g.symm.subset,fun x => ?_,
    fun i b => g.symm.subset (a _ (E.symm i).2 b)⟩
  obtain ⟨A,m,v⟩ := c x
  obtain ⟨D,hd,r⟩ := d A m
  exact ⟨E ⟨D,hd⟩,by dsimp only; rw [E.symm_apply_apply]; exact r v⟩

end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Atlas
