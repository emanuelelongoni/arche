import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Pave

/-! Step 6. Keep the strips whose interiors lie outside every earlier disc. For a point on a cut as well as a point off the drawing use the first closed disc containing it. -/

noncomputable section
namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Keep

open Set Metric Filter Topology
open scoped Classical Manifold ContDiff RealInnerProductSpace
open Function Arche.Lessons.Manifolds Arche.Lessons.Manifolds.ChartFields
open Curves RoundCharts Assembly Windows Projection Shared Gaps MatchEdges SheetDisc RimCuts Pave Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1
set_option linter.unusedSectionVars false
set_option maxHeartbeats 950000


variable {M : Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold (𝓡 2) ∞ M] [IsManifold (𝓡 2) 1 M] [T2Space M]

variable {G : Sketch M} {n : ℕ} {D : Fin n → Round M} (P : ∀ i, Project G (D i))
abbrev All := Σ i : Fin n, Gap (P i)
def face (j : All P) := tile j.2
def Kept (j : All P) := ∀ i, i < j.1 → (face P j).interior ⊆ (D i).discᶜ
abbrev Face := {j : All P // Kept P j}
def sheet (j : Face P) := face P j.val

lemma which (j : All P) (i : Fin n) : (face P j).interior ⊆ (D i).discᶜ ∪ (D i).core := by
  intro x h
  by_cases m : x ∈ (D i).disc
  · exact .inr (((D i).split m).resolve_right fun r =>
      Set.disjoint_left.mp (outside j.2) h ((P i).rim r))
  exact .inl m

lemma chosen (j : All P) {x} (hx : x ∈ (face P j).closed)
    (first : ∀ i, i < j.1 → x ∉ (D i).disc) : Kept P j := by
  intro i hi
  rw [← closure_eq] at hx
  have hit := mem_closure_iff.mp hx _ (D i).closed.isOpen_compl (first _ hi)
  exact (conn _).subset_left_of_subset_union (D i).closed.isOpen_compl (D i).op
    (Set.disjoint_left.mpr fun _ h m => h ((D i).core_sub m))
    (which P j i) (by rwa [inter_comm])

lemma cover (cov : ∀ x, ∃ i, x ∈ (D i).core) (x : M) :
    ∃ j : Face P, x ∈ (sheet P j).closed := by
  let L := Finset.univ.filter fun i => x ∈ (D i).disc
  have mem (i) : i ∈ L ↔ x ∈ (D i).disc := by simp [L]
  obtain ⟨i,m⟩ := cov x
  have ne : L.Nonempty := ⟨i,(mem _).mpr ((D i).core_sub m)⟩
  let k := L.min' ne
  obtain ⟨g,hg⟩ := Pave.all (P k) x ((mem _).mp (Finset.min'_mem L ne))
  let j : All P := ⟨k,g⟩
  have kept : Kept P j := chosen P j hg fun l lt a =>
    lt.not_ge (Finset.min'_le L _ ((mem _).mpr a))
  exact ⟨⟨j,kept⟩,hg⟩

lemma off (i j : Face P) (lt : i.val.1 < j.val.1) :
    (sheet P j).closed ⊆ (D i.val.1).coreᶜ := by
  rw [← closure_eq]
  exact closure_minimal (fun _ h m => j.property _ lt h ((D i.val.1).core_sub m))
    (D i.val.1).op.isClosed_compl

lemma meet (i j : Face P) (lt : i.val.1 < j.val.1) :
    (sheet P i).closed ∩ (sheet P j).closed ⊆ G.lines := by
  rintro x ⟨a,b⟩
  exact (P i.val.1).rim (((D i.val.1).split (inside i.val.2 a)).resolve_left (off P i j lt b))

lemma dis (i j : Face P) (n : i ≠ j) : Disjoint (sheet P i).interior (sheet P j).interior := by
  have sub (u : Face P) : (sheet P u).interior ⊆ (D u.val.1).disc := by
    refine Subset.trans ?_ (inside u.val.2)
    rw [← closure_eq]
    exact subset_closure
  rcases lt_trichotomy i.val.1 j.val.1 with h|h|h
  · exact Set.disjoint_left.mpr fun _ a b => j.property _ h b (sub i a)
  · rcases i with ⟨⟨k,s⟩,u⟩
    rcases j with ⟨⟨l,t⟩,v⟩
    change k = l at h
    subst l
    exact apart s t (fun eq => n (Subtype.ext (congrArg (Sigma.mk k) eq)))
  · exact Set.disjoint_left.mpr fun _ a b => i.property _ h a (sub j b)

def V := G.P ∪ ⋃ i, (P i).vertices
lemma marks (i) : (P i).vertices ⊆ V P := fun _ h => .inr (mem_iUnion.mpr ⟨i,h⟩)

def layout (cov : ∀ x, ∃ i, x ∈ (D i).core) : Layout G (Face P) where
  T := sheet P
  V := V P
  fin := G.fp.union (Set.finite_iUnion fun i => (P i).fv)
  have_marks := subset_union_left
  old := union_subset subset_union_left (iUnion_subset fun _ _ h => h.1.1)
  tips i j := ⟨marks P _ ((tips i.val.2 j).1),marks P _ ((tips i.val.2 j).2)⟩
  dis := dis P
  cover := cover P cov
  off i := outside i.val.2
  meets i j ne := by
    rcases lt_trichotomy i.val.1 j.val.1 with h|h|h
    · exact meet P i j h
    · exact (ne (congrArg (fun k => (D k).c) h)).elim
    · rw [inter_comm]; exact meet P j i h
  vertical i p h := (vertical i.val.2 p h).trans (marks P _)
  graph i p := graph i.val.2 p

theorem construct [CompactSpace M] {C : Set (Curve M)} (h : Atlas.Fine C) {Z : Set M}
    (f : Z.Finite) : ∃ (H : Sketch M) (ι : Type) (_ : Finite ι), Z ⊆ H.P ∧ C ⊆ H.C ∧
      Nonempty (Layout H ι) := by
  obtain ⟨H,m,F,u,v,c,r⟩ := Atlas.build h f
  choose E _d e a using fun i => Projection.select H (F i) (r i)
  let A (i) := (a i).some
  have cov : ∀ x, ∃ i, x ∈ (E i).core := by
    intro x
    obtain ⟨i,hx⟩ := c x
    exact ⟨i,(e i).symm.subset hx⟩
  exact ⟨H,Face A,inferInstance,u,v,⟨layout A cov⟩⟩

end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Keep
