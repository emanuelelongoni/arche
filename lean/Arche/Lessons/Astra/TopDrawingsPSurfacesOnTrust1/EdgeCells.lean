import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1.EdgeAttach
import Arche.Lessons.Cells.Skeleton
import Arche.Lessons.Cells.Cylinder

set_option autoImplicit false
namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1.EdgeCells
noncomputable section

open Edge EdgeGeometry EdgeTree EdgeAttach
open Quiver (HasInvolutiveReverse)
open Arche.Lessons.Cells.Complex Arche.Lessons.Cells.Cylinder
open Arche.Lessons.Cells.Skeleton
open scoped unitInterval

/-- Starting with a point, take the cylinder once for paths and twice
for path homotopies, including their boundary subcomplexes. -/
def point : CW.{0,0} Unit where
  Cell n := PLift (n = 0)
  Φ _ := .const _ ()
  cover _ := ⟨⟨0,⟨rfl⟩⟩, ⟨0, Metric.mem_closedBall_self zero_le_one⟩,
    by change ‖(0 : E 0)‖ < 1; simp, rfl⟩
  inj := by
    rintro ⟨_,⟨rfl⟩⟩ ⟨_,⟨rfl⟩⟩ z z' _ _ _
    rw [Subsingleton.elim z z']
  border := by
    rintro _ ⟨rfl⟩ z hz
    rw [Subsingleton.elim z.val 0, norm_zero] at hz
    exact (zero_ne_one hz).elim
  closed_attach _ A _ _ := (Set.toFinite A).isClosed
  closed_union A _ := (Set.toFinite A).isClosed

def line := prod point
def square := prod line
def rim := (CW.Sub.empty square).join 2

lemma dim_line (c : Σ n, line.Cell n) : c.1 ≤ 1 := by
  rcases c with ⟨n,e⟩
  change PCell point n at e
  cases e with
  | edge h _ => exact h.down.le.trans zero_le_one
  | mid h => exact Nat.succ_le_succ h.down.le

lemma dim_square (c : Σ n, square.Cell n) : c.1 ≤ 2 := by
  rcases c with ⟨n,e⟩
  change PCell line n at e
  cases e with
  | edge h _ => exact (dim_line ⟨_,h⟩).trans (by decide)
  | mid h => exact Nat.succ_le_succ (dim_line ⟨_,h⟩)

lemma mem_rim (s t : I) :
    (((),s),t) ∈ rim.carrier ↔ (s = 0 ∨ s = 1) ∨ (t = 0 ∨ t = 1) := by
  have one : () ∈ point.sk 1 := point.mem_sk.mpr (Nat.lt_succ_of_le (point.cell ()).2.down.le)
  constructor
  · intro h
    have low2 := (CW.Sub.mem_join.mp h).resolve_left (fun k => k.elim)
    rcases of_low (C := line) (n := 2) low2 with h | ⟨k, hk, h⟩
    · exact .inr h.2
    have : k = 1 := by omega
    subst k
    rcases of_low (C := point) (n := 1) h with h | ⟨l, hl, h⟩
    · exact .inl h.2
    have := point.mem_sk.mp h
    omega
  · intro h
    apply CW.Sub.mem_join.mpr
    right
    rcases h with h | h
    · exact low_mid (C := line) (n := 1) (low_edge one h)
    · exact low_edge (C := line) (low_mid one) h

variable {X : Type} [TopologicalSpace X] (C : CW.{0,0} X)
def incl (A : Set X) : C(A,X) := ⟨Subtype.val,continuous_subtypeVal⟩

/-- Relative approximation on an interval, in particular into the graph
for n = 1, or into the union of graph and discs for n = 2. -/
theorem move_path {n : ℕ} (hn : 1 ≤ n) {a b : C.sk (n+1)} (p : Path a.val b.val) :
    ∃ q : Path a b, p.Homotopic (q.map continuous_subtypeVal) := by
  let f : C(Unit × I,X) := ⟨fun z => p z.2, by fun_prop⟩
  have ok : ∀ z ∈ (ends point).carrier, f z ∈ C.sk (n+1) := by
    rintro ⟨x,t⟩ h
    change p t ∈ _
    rcases mem_ends.mp h with rfl | rfl
    · rw [p.source]; exact a.2
    · rw [p.target]; exact b.2
  obtain ⟨g, ⟨H⟩, hg⟩ := into_skeleton line (ends point) (fun c => (dim_line c).trans hn) C f ok
  have bd (t : I) (ht : t = 0 ∨ t = 1) : g ((),t) = p t :=
    (H.map_one_left _).symm.trans (H.prop' 1 _ (mem_ends.mpr ht))
  let q : Path a b :=
    ⟨⟨fun t => ⟨g ((),t), hg _⟩, by fun_prop⟩,
      Subtype.ext ((bd 0 (.inl rfl)).trans p.source),
      Subtype.ext ((bd 1 (.inr rfl)).trans p.target)⟩
  exact ⟨q, ⟨⟨⟨⟨fun z => H (z.1,((),z.2)), by fun_prop⟩,
    fun _ => H.map_zero_left _, fun _ => H.map_one_left _⟩,
    fun s t ht => H.prop' s _ (mem_ends.mpr ht)⟩⟩⟩

/-- Relative approximation on a square, retaining all four sides. -/
theorem move_square {a b : C.sk 3} {p q : Path a b}
    (h : (p.map continuous_subtypeVal).Homotopic (q.map continuous_subtypeVal)) :
    p.Homotopic q := by
  obtain ⟨H⟩ := h
  let f : C((Unit × I) × I,X) := ⟨fun z => H (z.1.2,z.2), by fun_prop⟩
  have ok : ∀ z ∈ rim.carrier, f z ∈ C.sk 3 := by
    rintro ⟨⟨⟨⟩,s⟩,t⟩ hz
    change H (s,t) ∈ _
    rcases (mem_rim s t).mp hz with (rfl | rfl) | ht
    · rw [show H (0,t) = (p t).val from H.map_zero_left t]; exact (p t).2
    · rw [show H (1,t) = (q t).val from H.map_one_left t]; exact (q t).2
    · rw [show H (s,t) = (p t).val from H.prop' s t ht]; exact (p t).2
  obtain ⟨g, ⟨K⟩, hg⟩ := into_skeleton square rim dim_square C f ok
  have bd (s t : I) (ht : (s = 0 ∨ s = 1) ∨ (t = 0 ∨ t = 1)) :
      g (((),s),t) = H (s,t) :=
    (K.map_one_left _).symm.trans (K.prop' 1 _ ((mem_rim s t).mpr ht))
  exact ⟨⟨⟨⟨fun z => ⟨g (((),z.1),z.2), hg _⟩, by fun_prop⟩,
    fun t => Subtype.ext ((bd 0 t (.inl (.inl rfl))).trans (H.map_zero_left t)),
    fun t => Subtype.ext ((bd 1 t (.inl (.inr rfl))).trans (H.map_one_left t))⟩,
    fun s t ht => Subtype.ext ((bd s t (.inr ht)).trans (H.prop' s t ht))⟩⟩

variable {V : Type} [Quiver.{1} V] [HasInvolutiveReverse V]
variable {v : V} {S : Type} {F : List (Face V)}

/-- Part (c). For a simplicial realization take the CW structure by open
simplices and the two-skeleton built by gluing the triangles. Neither the
number nor the dimensions of higher cells need to be bounded. -/
theorem simplicial {T : Tree v S} {g : Drawing V (C.sk 3)} (b : Built T g F) :
    (g.map (incl (C.sk 3))).Complete F := by
  have h := edge_paths b
  constructor
  · intro a d p
    obtain ⟨q,hq⟩ := move_path C (n := 2) (by decide) (a := g.pt a) (b := g.pt d) p
    obtain ⟨w,hw⟩ := h.1 a d q
    refine ⟨w, ?_⟩
    rw [g.run_map]
    exact (hw.map (incl (C.sk 3))).trans hq.symm
  · intro a d p q
    rw [g.run_map, g.run_map, ← h.2]
    exact ⟨move_square C, fun k => k.map (incl (C.sk 3))⟩

end
end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1.EdgeCells
