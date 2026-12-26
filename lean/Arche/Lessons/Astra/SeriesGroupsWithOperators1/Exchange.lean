import Mathlib

namespace Arche.Lessons.Astra.SeriesGroupsWithOperators1.Exchange

open Submodule

variable {K V ι κ : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Search the remaining list until one entry is indispensable to the given
combination. Solving for that entry uses its nonzero coefficient. -/
lemma removeOne [DecidableEq κ] (v : κ → V) (J : Finset κ) (s : Set V) (x : V)
    (hx : x ∉ span K s) (h : x ∈ span K (s ∪ v '' ↑J)) :
    ∃ j ∈ J, v j ∈ span K (insert x (s ∪ v '' ↑(J.erase j))) := by
  induction J using Finset.induction_on with
  | empty => exact False.elim (hx (by simpa using h))
  | @insert j J hj ih =>
    rw [Finset.coe_insert,Set.image_insert_eq,Set.union_insert] at h
    by_cases h' : x ∈ span K (s ∪ v '' ↑J)
    · obtain ⟨i,hi,e⟩ := ih h'
      refine ⟨i,Finset.mem_insert_of_mem hi,span_mono ?_ e⟩
      apply Set.insert_subset_insert
      apply Set.union_subset_union (Set.Subset.refl _)
      apply Set.image_mono
      intro k hk
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hk).1,
        Finset.mem_insert_of_mem (Finset.mem_erase.mp hk).2⟩
    · refine ⟨j,Finset.mem_insert_self _ _,?_⟩
      rw [Finset.erase_insert hj]
      exact mem_span_insert_exchange h h'

/-- For any finite collection of independent entries (in particular every
initial segment), keep the span fixed while removing one index per entry. -/
lemma exchange [Fintype κ] (v : κ → V) (u : ι → V) (hu : LinearIndependent K u)
    (hs : ∀ i, u i ∈ span K (Set.range v)) (I : Finset ι) :
    ∃ J : Finset κ, J.card + I.card = Fintype.card κ ∧
      span K (u '' ↑I ∪ v '' ↑J) = span K (Set.range v) := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨Finset.univ,by simp,by simp⟩
  | @insert i I hi ih =>
    obtain ⟨J,c,e⟩ := ih
    have hu' : u i ∉ span K (u '' ↑I) :=
      (hu.linearIndepOn I).notMem_span_iff.mpr ⟨hu.linearIndepOn _,hi⟩
    have hx : u i ∈ span K (u '' ↑I ∪ v '' ↑J) := e.symm ▸ hs i
    obtain ⟨j,hj,h⟩ := removeOne v J _ _ hu' hx
    refine ⟨J.erase j,?_,?_⟩
    · rw [Finset.card_insert_of_notMem hi]
      have := Finset.card_erase_add_one hj
      omega
    · rw [Finset.coe_insert,Set.image_insert_eq,Set.insert_union,← e,
        ← span_insert_eq_span hx,← span_insert_eq_span h]
      have decomp : u '' ↑I ∪ v '' ↑J = insert (v j) (u '' ↑I ∪ v '' ↑(J.erase j)) := by
        rw [← Set.union_insert,← Set.image_insert_eq,← Finset.coe_insert,Finset.insert_erase hj]
      rw [decomp,Set.insert_comm]

lemma bound [Fintype κ] (b : Module.Basis κ K V) (u : ι → V)
    (hu : LinearIndependent K u) (I : Finset ι) : I.card ≤ Fintype.card κ := by
  obtain ⟨J,c,_⟩ := exchange b u hu (fun i => by rw [b.span_eq]; trivial) I
  omega

theorem certificate {n : ℕ} (b : Module.Basis (Fin n) K V) (b' : Module.Basis ι K V) :
    Finite ι ∧ Nat.card ι = n := by
  classical
  have fin : Finite ι := by
    by_contra! h
    let j := Infinite.natEmbedding ι
    have hle := bound b b' b'.linearIndependent ((Finset.range (n+1)).map j)
    simp at hle
  let := Fintype.ofFinite ι
  refine ⟨fin,le_antisymm ?_ ?_⟩
  · simpa [Nat.card_eq_fintype_card] using bound b b' b'.linearIndependent Finset.univ
  · simpa [Nat.card_eq_fintype_card] using bound b' b b.linearIndependent Finset.univ

end Arche.Lessons.Astra.SeriesGroupsWithOperators1.Exchange
