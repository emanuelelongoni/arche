import Arche.Lessons.Matroids.Rado

namespace Arche.Lessons.Astra.ClaimsCombOrderHall2.Vectors

open Finset Submodule Module Arche.Lessons.Matroids.Rado
open scoped Classical

variable (K : Type*) [Field K] {V : Type} [AddCommGroup V] [Module K V]

/-- Dimension supplies precisely the submodularity needed when crossing out candidates. -/
noncomputable def dimRank : Rank V where
  r S := finrank K (span K (S : Set V))
  bound S := by simpa using finrank_span_le_card (R := K) (S : Set V)
  mono h := Submodule.finrank_mono (span_mono (Finset.coe_subset.mpr h))
  sub S T := by
    rw [coe_union, coe_inter, span_union,
      ← finrank_sup_add_finrank_inf_eq (span K (S : Set V)) (span K (T : Set V))]
    apply Nat.add_le_add_left
    exact Submodule.finrank_mono (le_inf (span_mono Set.inter_subset_left)
      (span_mono Set.inter_subset_right))

variable {A : Type} [Fintype A]

theorem vectors (N : A → Finset V) :
    (∃ v : A → V, (∀ a, v a ∈ N a) ∧ LinearIndependent K v) ↔
      ∀ S : Finset A, S.card ≤ finrank K (span K (S.biUnion N : Set V)) := by
  constructor
  · rintro ⟨v,hv,li⟩ S
    have part := li.comp (fun i : S => i.val) Subtype.val_injective
    have d := linearIndependent_iff_card_le_finrank_span.mp part
    rw [Fintype.card_coe] at d
    refine d.trans (Submodule.finrank_mono (span_mono ?_))
    rintro _ ⟨i,rfl⟩
    exact mem_biUnion.mpr ⟨i.val,i.property,hv _⟩
  intro h
  let M := dimRank K (V := V)
  -- Minimize the number of remaining entries, preserving every dimension test.
  let possible := fun n : ℕ => ∃ B : A → Finset V, Good M B ∧
    (∀ a, B a ⊆ N a) ∧ ∑ a, (B a).card = n
  have ex : ∃ n, possible n := ⟨_,N,h,fun _ => Subset.rfl,rfl⟩
  obtain ⟨B,hB,sub,size⟩ := Nat.find_spec ex
  have single (a : A) : ∃ x, B a = {x} := by
    apply card_eq_one.mp
    have pos := (hB {a}).trans (M.bound _)
    simp only [card_singleton, singleton_biUnion] at pos
    refine le_antisymm ?_ pos
    by_contra! big
    obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp big
    have smaller : ∃ z ∈ B a, Good M (cut B a z) := by
      rcases prune M hB a ne with h₁ | h₂
      · exact ⟨x,hx,h₁⟩
      · exact ⟨y,hy,h₂⟩
    obtain ⟨z,hz,hcut⟩ := smaller
    have incl (i : A) : cut B a z i ⊆ B i := by
      unfold cut
      split
      · exact erase_subset _ _
      · exact Subset.rfl
    have min := Nat.find_min' ex (m := ∑ i, (cut B a z i).card)
      ⟨_,hcut,fun i => (incl i).trans (sub i),rfl⟩
    rw [← size] at min
    exact min.not_gt (sum_lt_sum (fun i _ => card_le_card (incl i))
      ⟨a,mem_univ _,by simpa [cut] using card_erase_lt_of_mem hz⟩)
  choose v hv using single
  refine ⟨v,fun a => sub a (by simp [hv]), linearIndependent_iff_card_le_finrank_span.mpr ?_⟩
  have all : (univ.biUnion B : Set V) = Set.range v := by
    ext x
    simp [hv,eq_comm]
  have final : (univ : Finset A).card ≤ finrank K (span K (univ.biUnion B : Set V)) := hB univ
  rw [all,card_univ] at final
  exact final

end Arche.Lessons.Astra.ClaimsCombOrderHall2.Vectors
