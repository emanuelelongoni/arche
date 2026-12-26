import Arche.Lessons.GroupSeries.SeriesTools
import Mathlib.Tactic

/-!
The index of the last term of a chain of subgroups is the product of the indices of its steps, and
the order of a group is the product of the orders of the factors of a subnormal series.
-/

namespace Arche.Lessons.GroupSeries.OrderFromFactors

open Arche.Lessons.GroupSeries.Defs Arche.Lessons.GroupSeries.Tools

universe u

variable {G : Type u} [Group G]

/-- Part 1, by induction on the number of steps; no normality is assumed. An index is the
cardinality of the set `Gᵢ / Gᵢ₊₁` of left cosets. -/
theorem index_of_chain : ∀ (n : ℕ) (f : Fin (n + 1) → Subgroup G), f 0 = ⊤ →
    (∀ i : Fin n, f i.succ ≤ f i.castSucc) →
    (Finite (G ⧸ f (Fin.last n)) ↔
      ∀ i : Fin n, Finite (f i.castSucc ⧸ (f i.succ).subgroupOf (f i.castSucc))) ∧
    (f (Fin.last n)).index = ∏ i : Fin n, (f i.succ).relIndex (f i.castSucc)
  | 0, f, h0, _ => by
    have h : f (Fin.last 0) = ⊤ := h0
    rw [h]
    refine ⟨⟨fun _ i => i.elim0, fun _ => ?_⟩, by simp⟩
    exact Subgroup.index_ne_zero_iff_finite.1 (by simp)
  | n + 1, f, h0, hs => by
    obtain ⟨h1, h2⟩ := index_of_chain n (fun i => f i.castSucc) h0 fun i => hs i.castSucc
    have hm : (f (Fin.last (n + 1))).index =
        (f (Fin.last n).castSucc).index *
          (f (Fin.last n).succ).relIndex (f (Fin.last n).castSucc) := by
      rw [mul_comm, Subgroup.relIndex_mul_index (hs (Fin.last n)), Fin.succ_last]
    refine ⟨?_, ?_⟩
    · rw [← Subgroup.index_ne_zero_iff_finite, hm, mul_ne_zero_iff,
        Subgroup.index_ne_zero_iff_finite, h1, Fin.forall_fin_succ']
      exact and_congr Iff.rfl Subgroup.index_ne_zero_iff_finite
    · rw [hm, h2, Fin.prod_univ_castSucc]
      rfl

open Classical in
/-- grp.series.order-from-factors.proof-multiply-indices-down-the-chain -/
theorem order_from_factors :
    (∀ (n : ℕ) (f : Fin (n + 1) → Subgroup G), f 0 = ⊤ →
      (∀ i : Fin n, f i.succ ≤ f i.castSucc) →
      (Finite (G ⧸ f (Fin.last n)) ↔
        ∀ i : Fin n, Finite (f i.castSucc ⧸ (f i.succ).subgroupOf (f i.castSucc))) ∧
      (Finite (G ⧸ f (Fin.last n)) →
        (f (Fin.last n)).index = ∏ i : Fin n, (f i.succ).relIndex (f i.castSucc))) ∧
    ∀ (S : Series G) (hS : S.IsSubnormal),
      (∀ i : Fin S.length, haveI := hS i
        Nat.card (Factor (S.term i.castSucc) (S.term i.succ)) =
          (S.term i.succ).relIndex (S.term i.castSucc)) ∧
      (Finite G ↔ ∀ i : Fin S.length, haveI := hS i
        Finite (Factor (S.term i.castSucc) (S.term i.succ))) ∧
      (Finite G →
        (Nat.card G = ∏ i : Fin S.length, haveI := hS i
          Nat.card (Factor (S.term i.castSucc) (S.term i.succ))) ∧
        Nat.card G = ∏ i : Fin S.length with haveI := hS i
            Nontrivial (Factor (S.term i.castSucc) (S.term i.succ)),
          haveI := hS i
          Nat.card (Factor (S.term i.castSucc) (S.term i.succ))) := by
  refine ⟨fun n f h0 hs => ⟨(index_of_chain n f h0 hs).1, fun _ => (index_of_chain n f h0 hs).2⟩,
    fun S hS => ?_⟩
  obtain ⟨h1, h2⟩ := index_of_chain S.length S.term S.first S.step
  have hcard : Nat.card G = ∏ i : Fin S.length, haveI := hS i
      Nat.card (Factor (S.term i.castSucc) (S.term i.succ)) := by
    rw [← Subgroup.index_bot, ← S.last, h2]; rfl
  refine ⟨fun i => rfl, ?_, fun _ => ⟨hcard, hcard.trans ?_⟩⟩
  · rw [← h1, S.last]
    exact (QuotientGroup.quotientBot (G := G)).toEquiv.finite_iff.symm
  · refine (Finset.prod_filter_of_ne fun i _ hi => ?_).symm
    by_contra hn
    have := hS i
    have := not_nontrivial_iff_subsingleton.1 hn
    exact hi (Nat.card_unique)

end Arche.Lessons.GroupSeries.OrderFromFactors
