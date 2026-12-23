import Arche.Lessons.TopologicalCombinatorics.Gale
import Arche.Lessons.TopologicalCombinatorics.SphereBound

/-! geo.discrete.kneser.proof-by-gale-points: the chromatic number of the Kneser graph by
points on a sphere. -/

open Set
namespace Arche.Lessons.TopologicalCombinatorics.Kneser
open Shared

/-- The Kneser graph: the sets with `k` of `n` elements, joined if they are disjoint. The
condition `A ≠ B` only matters for `k = 0`. -/
def kneser (n k : ℕ) : SimpleGraph {A : Finset (Fin n) // A.card = k} where
  Adj A B := A ≠ B ∧ Disjoint A.val B.val
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- For `k ≥ 1` disjoint sets with `k` elements are different. -/
lemma ne_of_disjoint {n k : ℕ} (hk : 1 ≤ k) {A B : Finset (Fin n)} (hA : A.card = k)
    (h : Disjoint A B) : A ≠ B := by
  rintro rfl
  rw [disjoint_self, Finset.bot_eq_empty] at h
  simp [h] at hA
  omega

lemma adj_iff {n k : ℕ} (hk : 1 ≤ k) (A B : {A : Finset (Fin n) // A.card = k}) :
    (kneser n k).Adj A B ↔ Disjoint A.val B.val :=
  ⟨fun h => h.2, fun h => ⟨fun e => ne_of_disjoint hk A.2 h (congrArg _ e), h⟩⟩

/-- Step 1. `n - 2k + 2` colours are enough: use the smallest element, cut off at the end. -/
lemma enough {n k : ℕ} (hk : 1 ≤ k) (hn : 2*k ≤ n) : (kneser n k).Colorable (n-2*k+2) := by
  classical
  have ne (A : {A : Finset (Fin n) // A.card = k}) : A.val.Nonempty :=
    Finset.card_pos.mp (by rw [A.2]; exact hk)
  let c (A : {A : Finset (Fin n) // A.card = k}) : ℕ := min (A.val.min' (ne A)).val (n-2*k+1)
  refine ⟨SimpleGraph.Coloring.mk (fun A => (⟨c A, by simp only [c]; omega⟩ : Fin (n-2*k+2)))
    fun {A B} adj e => ?_⟩
  have e : c A = c B := congrArg Fin.val e
  have dis := adj.2
  by_cases small : c A < n-2*k+1
  · -- both sets contain the colour
    have a : c A = (A.val.min' (ne A)).val := by simp only [c] at small ⊢; omega
    have b : c B = (B.val.min' (ne B)).val := by rw [e] at small; simp only [c] at small ⊢; omega
    have same : A.val.min' (ne A) = B.val.min' (ne B) := Fin.ext (by rw [← a, ← b, e])
    exact Finset.disjoint_left.mp dis (A.val.min'_mem _) (same ▸ B.val.min'_mem _)
  · -- both sets are subsets of the `2k - 1` largest numbers
    let T := Finset.univ.filter fun i : Fin n => n-2*k+1 ≤ i.val
    have sub (A : {A : Finset (Fin n) // A.card = k}) (h : ¬c A < n-2*k+1) : A.val ⊆ T := by
      intro i hi
      have := Fin.le_def.mp (A.val.min'_le i hi)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [c] at h
      omega
    have cT : T.card ≤ 2*k-1 := by
      rw [← Finset.card_map Fin.valEmbedding]
      refine (Finset.card_le_card (t := Finset.Ico (n-2*k+1) n) fun i hi => ?_).trans ?_
      · obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
        exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2, j.2⟩
      · rw [Nat.card_Ico]; omega
    have := Finset.card_le_card (Finset.union_subset (sub A small) (sub B (e ▸ small)))
    rw [Finset.card_union_of_disjoint dis, A.2, B.2] at this
    omega

/-- Step 2. `n - 2k + 1` colours are not enough. -/
lemma notEnough {n k : ℕ} (hk : 1 ≤ k) (hn : 2*k ≤ n) :
    ¬(kneser n k).Colorable (n-2*k+1) := by
  classical
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_sub_cancel_left]
  rcases Nat.eq_zero_or_pos d with rfl|hd
  · -- two disjoint sets and one colour
    rintro ⟨c⟩
    let A : Finset (Fin (2*k+0)) := (Finset.range k).attachFin fun i hi => by
      have := Finset.mem_range.mp hi; omega
    let B : Finset (Fin (2*k+0)) := (Finset.Ico k (2*k)).attachFin fun i hi => by
      have := Finset.mem_Ico.mp hi; omega
    have cA : A.card = k := by simp [A]
    have cB : B.card = k := by simp [B]; omega
    have dis : Disjoint A B := by
      refine Finset.disjoint_left.mpr fun i a b => ?_
      simp only [A, B, Finset.mem_attachFin, Finset.mem_range, Finset.mem_Ico] at a b
      omega
    exact c.valid ((adj_iff hk ⟨A,cA⟩ ⟨B,cB⟩).mpr dis) (Subsingleton.elim (α := Fin 1) _ _)
  · obtain ⟨v,hv⟩ := Gale.gale (d := d) hk rfl
    refine SphereBound.bound _ hd (fun A => cap v A.val) (fun A => isOpen_cap v A.val) ?_ ?_
    · refine eq_univ_of_forall fun x => ?_
      obtain ⟨A,_,cA,h⟩ := hv x
      exact mem_iUnion.mpr ⟨⟨A,cA⟩, h⟩
    · rintro A B ⟨x,hA,hB⟩
      exact (adj_iff hk A B).mpr (cap_disjoint hA hB)

/-- geo.discrete.kneser.proof-by-gale-points: for `k ≥ 1` and `n ≥ 2k` the least number of
colours of the Kneser graph is `n - 2k + 2`. -/
theorem chromatic {n k : ℕ} (hk : 1 ≤ k) (hn : 2*k ≤ n) :
    (kneser n k).chromaticNumber = (n-2*k+2 : ℕ) :=
  SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable.mpr ⟨enough hk hn, notEnough hk hn⟩

end Arche.Lessons.TopologicalCombinatorics.Kneser
