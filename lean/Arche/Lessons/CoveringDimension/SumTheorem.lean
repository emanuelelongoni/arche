import Arche.Lessons.CoveringDimension.Shrinking

/-!
# The countable sum theorem

Steps 1 to 3 of `top.dimension.sum.proof`. The example of the statement (step 4) is in
`Sum.lean`. Here `m = n + 1`, so `CovLE X m` is `dim X ≤ n`.
-/

namespace Arche.Lessons.CoveringDimension.SumTheorem
open Set Basic

variable {X : Type*} [MetricSpace X]

/-- Step 1. Reduce the overlaps on a closed piece `A`: `U' i = U i ∖ (A ∖ B i)`. -/
theorem one_piece {m k : ℕ} {A : Set X} (hA : IsClosed A) (hd : CovLE A m) {U : Fin k → Set X}
    (hU : ∀ i, IsOpen (U i)) (hc : ∀ x, ∃ i, x ∈ U i) :
    ∃ V : Fin k → Set X, IsShrinking U V ∧ (∀ i, closure (V i) ⊆ U i) ∧
      ∀ x ∈ A, {i | x ∈ closure (V i)}.encard ≤ m := by
  -- `B i = O i ∩ A`
  obtain ⟨O, hO, hOc, hOU, ho⟩ := covLE_coe_iff.1 hd k U hU fun x _ => hc x
  let U' : Fin k → Set X := fun i => U i \ (A \ O i)
  have oU' : ∀ i, IsOpen (U' i) := fun i => (hU i).sdiff <| by
    rw [sdiff_eq]; exact hA.inter (hO i).isClosed_compl
  obtain ⟨V, hV, hcl⟩ := Shrinking.smaller oU' fun x => by
    by_cases hx : x ∈ A
    · obtain ⟨i, hi⟩ := hOc x hx
      exact ⟨i, hOU i ⟨hi, hx⟩, fun h => h.2 hi⟩
    · obtain ⟨i, hi⟩ := hc x
      exact ⟨i, hi, fun h => hx h.1⟩
  refine ⟨V, ⟨hV.isOpen, hV.cover, fun i => (hV.sub i).trans sdiff_subset⟩,
    fun i => (hcl i).trans sdiff_subset, fun x hx => (encard_le_encard fun i hi => ?_).trans
      (ho x hx)⟩
  by_contra hn
  exact (hcl i hi).2 ⟨hx, hn⟩

/-- Step 2. Correct the covering on `A 0, A 1, …` one after the other, and take the
intersection. -/
theorem closed_covering {m k : ℕ} {A : ℕ → Set X} (hA : ∀ j, IsClosed (A j))
    (hAc : ⋃ j, A j = univ) (hd : ∀ j, CovLE (A j) m) {U : Fin k → Set X}
    (hU : ∀ i, IsOpen (U i)) (hc : ∀ x, ∃ i, x ∈ U i) :
    ∃ F : Fin k → Set X, (∀ i, IsClosed (F i)) ∧ (∀ x, ∃ i, x ∈ F i) ∧ (∀ i, F i ⊆ U i) ∧
      OrdLE m F := by
  let S := {U : Fin k → Set X // (∀ i, IsOpen (U i)) ∧ ∀ x, ∃ i, x ∈ U i}
  choose V hV hcl ho using fun (j : ℕ) (U : S) => one_piece (hA j) (hd j) U.2.1 U.2.2
  let u : ℕ → S := fun j => Nat.rec ⟨U, hU, hc⟩ (fun j W => ⟨V j W, (hV j W).isOpen, (hV j W).cover⟩) j
  have ucl : ∀ j i, closure ((u (j + 1)).1 i) ⊆ (u j).1 i := fun j i => hcl j (u j) i
  have anti : ∀ i, Antitone fun j => (u j).1 i := fun i =>
    antitone_nat_of_succ_le fun j => subset_closure.trans (ucl j i)
  let F : Fin k → Set X := fun i => ⋂ j, closure ((u (j + 1)).1 i)
  have hF : ∀ i, F i = ⋂ j, (u j).1 i := fun i => Subset.antisymm
    (iInter_mono fun j => ucl j i)
    (subset_iInter fun j => (iInter_subset _ (j + 1)).trans subset_closure)
  refine ⟨F, fun i => isClosed_iInter fun _ => isClosed_closure, fun x => ?_, fun i => ?_,
    fun x => ?_⟩
  · -- one index `i` occurs for infinitely many `j`
    choose i hi using fun j => (u j).2.2 x
    obtain ⟨i₀, hinf⟩ := Finite.exists_infinite_fiber i
    refine ⟨i₀, ?_⟩
    rw [hF, mem_iInter]
    intro j
    obtain ⟨l, hl, hjl⟩ := (infinite_coe_iff.1 hinf).exists_gt j
    have : i l = i₀ := hl
    exact anti i₀ hjl.le (this ▸ hi l)
  · rw [hF]; exact iInter_subset _ 0
  · obtain ⟨j, hj⟩ := mem_iUnion.1 (hAc ▸ mem_univ x)
    exact (encard_le_encard (show {i | x ∈ F i} ⊆ {i | x ∈ closure (V j (u j) i)} from
      fun i hi => mem_iInter.1 hi j)).trans (ho j (u j) x hj)

/-- The countable sum theorem, steps 1 to 3 of `top.dimension.sum.proof`, with `m = n + 1` for
the integer `n ≥ -1`: if `X` is the union of the closed sets `A 0, A 1, …` with `dim (A j) ≤ n`
for all `j`, then `dim X ≤ n`. -/
theorem countable_sum {m : ℕ} {A : ℕ → Set X} (hA : ∀ j, IsClosed (A j))
    (hAc : ⋃ j, A j = univ) (hd : ∀ j, CovLE (A j) m) : CovLE X m := by
  intro k U hU hc
  -- Step 3
  obtain ⟨F, hF, hFc, hFU, ho⟩ := closed_covering hA hAc hd hU hc
  obtain ⟨W, hW, hFW, hWU, hWo⟩ := Shrinking.larger hF hU hFU ho
  exact ⟨W, ⟨hW, fun x => (hFc x).imp fun i hi => hFW i hi, hWU⟩, hWo⟩

/-- The sum theorem for a countable index type, which may be empty. -/
theorem countable_sum' {ι : Type*} [Countable ι] {m : ℕ} {A : ι → Set X}
    (hA : ∀ j, IsClosed (A j)) (hAc : ⋃ j, A j = univ) (hd : ∀ j, CovLE (A j) m) :
    CovLE X m := by
  rcases isEmpty_or_nonempty ι with h | h
  · have : IsEmpty X := ⟨fun x => by
      obtain ⟨j, _⟩ := mem_iUnion.1 (hAc ▸ mem_univ x)
      exact h.elim j⟩
    exact CovLE.of_isEmpty m
  · obtain ⟨e, he⟩ := exists_surjective_nat ι
    exact countable_sum (A := fun j => A (e j)) (fun j => hA _)
      (by rw [← hAc]; exact he.iUnion_comp A) fun j => hd _

/-- A subset `B` of `S`, regarded as a subset of the space `S`, has the same dimension. -/
theorem covLE_preimage_iff {S B : Set X} (h : B ⊆ S) {m : ℕ} :
    CovLE (Subtype.val ⁻¹' B : Set S) m ↔ CovLE B m := by
  have e := Topology.IsEmbedding.subtypeVal.homeomorphImage (Subtype.val ⁻¹' B : Set S)
  rw [covLE_congr e]
  have : Subtype.val '' (Subtype.val ⁻¹' B : Set S) = B := by
    rw [Subtype.image_preimage_coe, inter_eq_right.2 h]
  rw [this]

/-- The sum theorem for a subset `S` of `X` and countably many pieces that are closed in `S`. -/
theorem countable_sum_subset {ι : Type*} [Countable ι] {m : ℕ} {S : Set X} {A : ι → Set X}
    (hA : ∀ j, IsClosed (Subtype.val ⁻¹' A j : Set S)) (hAS : ∀ j, A j ⊆ S)
    (hS : S ⊆ ⋃ j, A j) (hd : ∀ j, CovLE (A j) m) : CovLE S m := by
  refine countable_sum' hA ?_ fun j => (covLE_preimage_iff (hAS j)).2 (hd j)
  rw [← preimage_iUnion]
  exact eq_univ_of_forall fun x => hS x.2

end Arche.Lessons.CoveringDimension.SumTheorem
