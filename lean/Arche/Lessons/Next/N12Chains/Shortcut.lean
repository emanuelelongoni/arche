import Arche.Lessons.MarkovChains.Commute
import Mathlib.Combinatorics.SimpleGraph.Operations

/-!
# A new street can make the way longer

`Commute.walk` is the walk on a graph, in which every neighbour is the next vertex with the same
chance, and `Commute.time C b a` is the mean time from `a` to `b`: the sum over `t` of the chance that
the walker has not been in `b` up to the time `t`.
-/

set_option autoImplicit false

open Finset SimpleGraph
open Arche.Lessons.MarkovChains.Commute (Hit deg walk time hitting)
noncomputable section
namespace Arche.Lessons.Next.N12Chains.Shortcut

/-- The claim: in a connected finite graph a new edge does not make the mean time from `a` to `b`
larger. -/
def Claim : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (conn : G.Connected) (a b : V) (ne : a ≠ b) (x y : V) [DecidableRel (G ⊔ edge x y).Adj],
    x ≠ y → ¬ G.Adj x y →
      time (walk (G ⊔ edge x y) (conn.mono le_sup_left) a b ne) b a ≤ time (walk G conn a b ne) b a

/-- The path `a - b - c`, with `a = 0`, `b = 1` and `c = 2`. -/
def path : SimpleGraph (Fin 3) where
  Adj x y := (x = 1 ∧ y ≠ 1) ∨ (x ≠ 1 ∧ y = 1)
  symm := ⟨fun _ _ h => h.elim (fun h => .inr ⟨h.2, h.1⟩) fun h => .inl ⟨h.2, h.1⟩⟩
  loopless := ⟨fun _ h => h.elim (fun h => h.2 h.1) fun h => h.1 h.2⟩

instance : DecidableRel path.Adj := fun x y => by unfold path; infer_instance

lemma connected : path.Connected := by
  have h (x : Fin 3) : path.Reachable x 1 := by
    by_cases e : x = 1
    · rw [e]
    · exact Adj.reachable (.inr ⟨e, rfl⟩)
  exact ⟨fun x y => (h x).trans (h y).symm⟩

lemma path_adj (x y : Fin 3) : path.Adj x y ↔ (x = 1 ∧ y ≠ 1) ∨ (x ≠ 1 ∧ y = 1) := Iff.rfl

/-- With the edge `ac` the graph is a triangle. -/
lemma triangle (x y : Fin 3) : (path ⊔ edge 0 2).Adj x y ↔ x ≠ y := by
  rw [sup_adj, edge_adj]
  revert x y
  decide

/-- The mean times in the path: `1` from the end to the middle, since there is no choice, and
`h = 1 + (1 + h) / 2` for the way back. -/
lemma before (ne : (0 : Fin 3) ≠ 1) :
    time (walk path connected 0 1 ne) 1 0 = 1 ∧ time (walk path connected 0 1 ne) 0 1 = 3 := by
  have there := hitting path connected 0 1 ne 1
  have back := hitting path connected 0 1 ne 0
  constructor
  · have h := there.2 0 (by decide)
    simp only [Fin.sum_univ_three, deg, adjMatrix_apply, path_adj, there.1] at h
    norm_num at h
    exact h
  · have h1 := back.2 1 (by decide)
    have h2 := back.2 2 (by decide)
    simp only [Fin.sum_univ_three, deg, adjMatrix_apply, path_adj, back.1] at h1 h2
    norm_num at h1 h2
    linarith

/-- The mean time in the triangle, from any vertex to any other: by symmetry it is the same from the
third vertex, and `h = 1 + h / 2`. -/
lemma after [DecidableRel (path ⊔ edge 0 2).Adj] (conn : (path ⊔ edge 0 2).Connected)
    (ne : (0 : Fin 3) ≠ 1) :
    time (walk (path ⊔ edge 0 2) conn 0 1 ne) 1 0 = 2 ∧
      time (walk (path ⊔ edge 0 2) conn 0 1 ne) 0 1 = 2 := by
  have there := hitting _ conn 0 1 ne 1
  have back := hitting _ conn 0 1 ne 0
  constructor
  · have h0 := there.2 0 (by decide)
    have h2 := there.2 2 (by decide)
    simp only [Fin.sum_univ_three, deg, adjMatrix_apply, triangle, there.1] at h0 h2
    norm_num at h0 h2
    linarith
  · have h1 := back.2 1 (by decide)
    have h2 := back.2 2 (by decide)
    simp only [Fin.sum_univ_three, deg, adjMatrix_apply, triangle, back.1] at h1 h2
    norm_num at h1 h2
    linarith

/-- prob.chains.false-shortcut.witness. The claim is false. In the path the mean time from `a` to `b`
is `1`, and with the new edge `ac` it is `2`; the way back takes `3` before and `2` after; the way there
and back takes `4` before and after. -/
theorem false_shortcut [DecidableRel (path ⊔ edge 0 2).Adj] :
    ¬ Claim ∧
    (¬ path.Adj 0 2 ∧ ∀ x y, (path ⊔ edge 0 2).Adj x y ↔ x ≠ y) ∧
    ∀ ne : (0 : Fin 3) ≠ 1,
      let C := walk path connected 0 1 ne
      let C' := walk (path ⊔ edge 0 2) (connected.mono le_sup_left) 0 1 ne
      (time C 1 0 = 1 ∧ time C' 1 0 = 2) ∧ (time C 0 1 = 3 ∧ time C' 0 1 = 2) ∧
        time C 1 0 + time C 0 1 = 4 ∧ time C' 1 0 + time C' 0 1 = 4 := by
  refine ⟨fun claim => ?_, ⟨by decide, triangle⟩, fun ne => ?_⟩
  · have h := claim (Fin 3) path connected 0 1 (by decide) 0 2 (by decide) (by decide)
    rw [(before _).1, (after _ _).1] at h
    norm_num at h
  · obtain ⟨b1, b2⟩ := before ne
    obtain ⟨a1, a2⟩ := after (connected.mono le_sup_left) ne
    refine ⟨⟨b1, a1⟩, ⟨b2, a2⟩, ?_, ?_⟩
    · rw [b1, b2]; norm_num
    · rw [a1, a2]; norm_num

end Arche.Lessons.Next.N12Chains.Shortcut
