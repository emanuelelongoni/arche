import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Tactic

/-! The Kneser graph, and the colouring with `n - 2k + 2` colours that both proofs of the lower
bound for `geo.discrete.kneser` begin with. -/

namespace Arche.Lessons.DiscreteGeometry.KneserGraph
open Finset

/-- The Kneser graph: the sets with `k` of the `n` elements, joined if they are disjoint. (For
`k ≥ 1` disjoint sets with `k` elements are different.) -/
def kneser (n k : ℕ) : SimpleGraph {A : Finset (Fin n) // #A = k} where
  Adj A B := A ≠ B ∧ Disjoint A.1 B.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma adj_of_disjoint {n k : ℕ} (hk : 1 ≤ k) {A B : {A : Finset (Fin n) // #A = k}}
    (h : Disjoint A.1 B.1) : (kneser n k).Adj A B := by
  refine ⟨?_, h⟩
  rintro rfl
  rw [disjoint_self_iff_empty] at h
  have := A.2
  rw [h, card_empty] at this; omega

/-- Step 1: colour a set by its smallest element, and give one colour to all sets that lie in the
last `2k - 1` elements. (The elements and the colours are counted from `0`.) -/
theorem colorable (n k : ℕ) (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    (kneser n k).Colorable (n - 2 * k + 2) := by
  have hne : ∀ A : {A : Finset (Fin n) // #A = k}, A.1.Nonempty := fun A =>
    card_pos.1 (by rw [A.2]; omega)
  refine ⟨SimpleGraph.Coloring.mk
    (fun A => ⟨min (A.1.min' (hne A) : ℕ) (n - 2 * k + 1), by omega⟩) ?_⟩
  rintro A B ⟨-, hdis⟩ e
  have e : min (A.1.min' (hne A) : ℕ) (n - 2 * k + 1) =
      min (B.1.min' (hne B) : ℕ) (n - 2 * k + 1) := Fin.ext_iff.1 e
  have hA := A.1.min'_mem (hne A)
  have hB := B.1.min'_mem (hne B)
  by_cases h : (A.1.min' (hne A) : ℕ) < n - 2 * k + 1
  · -- the smallest element is common to both sets
    have : A.1.min' (hne A) = B.1.min' (hne B) := Fin.ext (by omega)
    exact disjoint_left.1 hdis hA (this ▸ hB)
  · -- both sets lie in a set with `2k - 1` elements
    have hsub : A.1 ∪ B.1 ⊆ univ.filter fun i : Fin n => n - 2 * k + 1 ≤ (i : ℕ) := by
      intro i hi
      rw [mem_filter]
      refine ⟨mem_univ i, ?_⟩
      rcases mem_union.1 hi with h' | h'
      · have : (A.1.min' (hne A) : ℕ) ≤ i := A.1.min'_le i h'
        omega
      · have : (B.1.min' (hne B) : ℕ) ≤ i := B.1.min'_le i h'
        omega
    have hcard : #(univ.filter fun i : Fin n => n - 2 * k + 1 ≤ (i : ℕ)) ≤ 2 * k - 1 := by
      have := card_le_card_of_injOn (s := univ.filter fun i : Fin n => n - 2 * k + 1 ≤ (i : ℕ))
        (t := Ico (n - 2 * k + 1) n) (fun i => (i : ℕ))
        (fun i hi => mem_coe.2 (mem_Ico.2 ⟨(mem_filter.1 hi).2, i.2⟩)) Fin.val_injective.injOn
      rw [Nat.card_Ico] at this
      omega
    have := (card_le_card hsub).trans hcard
    rw [card_union_of_disjoint hdis, A.2, B.2] at this
    omega

end Arche.Lessons.DiscreteGeometry.KneserGraph
