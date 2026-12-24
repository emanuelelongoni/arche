import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic
open SimpleGraph Finset
namespace Arche.Lessons.Extremal.Stability
open scoped Classical
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- The sum of the degrees in `B` counts an edge with an end in `B` once, and an edge within `B`
twice. -/
lemma ends (B : Finset V) (out : ∀ x y, G.Adj x y → x ∈ B ∨ y ∈ B) :
    ∑ v ∈ B, G.degree v =
      #G.edgeFinset + #(G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ B) := by
  have deg (v : V) : G.degree v = ∑ e ∈ G.edgeFinset, if v ∈ e then 1 else 0 := by
    rw [← card_filter, ← card_incidenceFinset_eq_degree, incidenceFinset_eq_filter]
  simp_rw [deg]
  rw [sum_comm, card_eq_sum_ones, card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun e he => ?_
  induction e with | _ a b
  have ab : G.Adj a b := mem_edgeFinset.mp he
  have o := out a b ab
  have two : B.filter (fun v => v ∈ s(a,b)) = ({a,b} : Finset V).filter (· ∈ B) := by
    ext v; simp [and_comm]
  rw [← card_filter, two, filter_insert, filter_singleton]
  have : a ∉ ({b} : Finset V) := by simpa using ab.ne
  by_cases ha : a ∈ B <;> by_cases hb : b ∈ B <;> simp_all

/-- comb.extremal.stability.proof. The removed edges are those with both ends outside the
neighbourhood of a vertex of the greatest degree. -/
theorem stability (free : G.CliqueFree 3) :
    ∃ D ⊆ G.edgeFinset,
      (#D : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 4 - #G.edgeFinset ∧
      (G.deleteEdges (D : Set (Sym2 V))).IsBipartite := by
  rcases isEmpty_or_nonempty V with he | he
  · refine ⟨∅, by simp, ?_, ?_⟩
    · have : #G.edgeFinset = 0 := card_eq_zero.mpr (by
        ext e; induction e with | _ a b; exact isEmptyElim a)
      simp [this]
    · exact ⟨⟨isEmptyElim, fun {a} => isEmptyElim a⟩⟩
  -- A vertex with the greatest degree.
  obtain ⟨x, hx⟩ := G.exists_maximal_degree_vertex
  let A := G.neighborFinset x
  let B := Aᶜ
  -- There are no edges within `A`.
  have inA (y z) (hy : y ∈ A) (hz : z ∈ A) : ¬G.Adj y z := fun a =>
    free {x,y,z} (is3Clique_triple_iff.mpr
      ⟨(G.mem_neighborFinset x y).mp hy, (G.mem_neighborFinset x z).mp hz, a⟩)
  have out (y z) (a : G.Adj y z) : y ∈ B ∨ z ∈ B := by
    by_contra! h
    exact inA y z (by simpa [B] using h.1) (by simpa [B] using h.2) a
  let D := G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ B
  -- The sum of the degrees in `B` is `m + b`, and at most `(n - Δ) Δ`.
  have count := ends G B out
  have le : ∑ v ∈ B, G.degree v ≤ #B * G.maxDegree :=
    (sum_le_card_nsmul B _ _ fun v _ => G.degree_le_maxDegree v).trans_eq (smul_eq_mul _ _)
  have cB : #B + G.maxDegree = Fintype.card V := by
    rw [hx, ← card_neighborFinset_eq_degree, card_compl_add_card]
  refine ⟨D, filter_subset _ _, ?_, ?_⟩
  · have key : (#G.edgeFinset : ℝ) + #D ≤ #B * G.maxDegree := by exact_mod_cast count ▸ le
    have n : (Fintype.card V : ℝ) = #B + G.maxDegree := by exact_mod_cast cB.symm
    rw [n]
    nlinarith [sq_nonneg ((#B : ℝ) - G.maxDegree)]
  · -- Every remaining edge joins `A` and `B`.
    refine (IsBipartiteWith.isBipartite (s := A) (t := B) ⟨?_, ?_⟩)
    · rw [disjoint_coe]; exact disjoint_compl_right
    · intro y z a
      rw [deleteEdges_adj] at a
      obtain ⟨a, nd⟩ := a
      have o := out y z a
      have nb : ¬(y ∈ B ∧ z ∈ B) := fun h => nd (by simp [D, a, h.1, h.2])
      simp only [mem_coe]
      by_cases hy : y ∈ A <;> by_cases hz : z ∈ A <;> simp_all [B]
end Arche.Lessons.Extremal.Stability
