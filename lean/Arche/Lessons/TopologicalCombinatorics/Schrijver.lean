import Arche.Lessons.TopologicalCombinatorics.Gale
import Arche.Lessons.TopologicalCombinatorics.SphereBound

/-! comb.topological.schrijver.proof: the stable sets alone need all colours. -/

open Set
namespace Arche.Lessons.TopologicalCombinatorics.Schrijver
open Shared Gale

/-- The graph of the stable sets with `k` elements, joined if they are disjoint. -/
def graph (n k : ℕ) : SimpleGraph {A : Finset (Fin n) // Stable A ∧ A.card = k} where
  Adj A B := A ≠ B ∧ Disjoint A.val B.val
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma different {n k : ℕ} (hk : 1 ≤ k) {A B : {A : Finset (Fin n) // Stable A ∧ A.card = k}}
    (h : Disjoint A.val B.val) : A ≠ B := by
  rintro rfl
  rw [disjoint_self, Finset.bot_eq_empty] at h
  have := A.2.2
  simp [h] at this
  omega

/-- The case `n = 2k`: the numbers of one parity are a stable set with `k` elements. -/
def parity (k r : ℕ) (hr : r < 2) : Finset (Fin (2*k)) :=
  ((Finset.range k).image fun i => 2*i+r).attachFin fun j hj => by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    have := Finset.mem_range.mp hi
    omega

lemma mem_parity {k r : ℕ} {hr : r < 2} {j : Fin (2*k)} (h : j ∈ parity k r hr) :
    j.val % 2 = r := by
  rw [parity, Finset.mem_attachFin] at h
  obtain ⟨i,_,e⟩ := Finset.mem_image.mp h
  omega

lemma parity_card (k r : ℕ) (hr : r < 2) : (parity k r hr).card = k := by
  rw [parity, Finset.card_attachFin, Finset.card_image_of_injective _ fun a b (h : 2*a+r = 2*b+r) => by
    omega, Finset.card_range]

lemma parity_stable (k r : ℕ) (hr : r < 2) : Stable (parity k r hr) := by
  refine ⟨fun i hi j hj e => ?_, ?_⟩
  · have := mem_parity hi; have := mem_parity hj; omega
  · rintro ⟨i,hi,j,hj,e,e'⟩
    have := mem_parity hi; have := mem_parity hj; omega

/-- Step 1. The bound for the graph of the stable sets. -/
lemma notColorable {n k : ℕ} (hk : 1 ≤ k) (hn : 2*k ≤ n) : ¬(graph n k).Colorable (n-2*k+1) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_sub_cancel_left]
  rcases Nat.eq_zero_or_pos d with rfl|hd
  · rintro ⟨c⟩
    let A : {A : Finset (Fin (2*k)) // Stable A ∧ A.card = k} :=
      ⟨parity k 0 (by omega), parity_stable _ _ _, parity_card _ _ _⟩
    let B : {A : Finset (Fin (2*k)) // Stable A ∧ A.card = k} :=
      ⟨parity k 1 (by omega), parity_stable _ _ _, parity_card _ _ _⟩
    have dis : Disjoint A.val B.val := Finset.disjoint_left.mpr fun i a b => by
      have a := mem_parity (hr := by omega) a
      have b := mem_parity (hr := by omega) b
      omega
    exact c.valid (v := A) (w := B) ⟨different hk dis, dis⟩ (Subsingleton.elim (α := Fin 1) _ _)
  · obtain ⟨v,hv⟩ := gale (d := d) hk rfl
    refine SphereBound.bound _ hd (fun A => cap v A.val) (fun A => isOpen_cap v A.val) ?_ ?_
    · refine eq_univ_of_forall fun x => ?_
      obtain ⟨A,sA,cA,h⟩ := hv x
      exact mem_iUnion.mpr ⟨⟨A,sA,cA⟩, h⟩
    · rintro A B ⟨x,hA,hB⟩
      have dis := cap_disjoint hA hB
      exact ⟨different hk dis, dis⟩

/-- comb.topological.schrijver.proof: in each colouring of the stable sets with `k` of `n`
elements with `n - 2k + 1` colours there are two disjoint sets with the same colour. -/
theorem schrijver {n k : ℕ} (hk : 1 ≤ k) (hn : 2*k ≤ n)
    (c : {A : Finset (Fin n) // Stable A ∧ A.card = k} → Fin (n-2*k+1)) :
    ∃ A B, A ≠ B ∧ Disjoint A.val B.val ∧ c A = c B := by
  by_contra! h
  exact notColorable hk hn ⟨SimpleGraph.Coloring.mk c fun {A B} adj => h A B adj.1 adj.2⟩

end Arche.Lessons.TopologicalCombinatorics.Schrijver
