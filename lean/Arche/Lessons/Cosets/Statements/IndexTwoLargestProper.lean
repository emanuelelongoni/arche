import Mathlib

namespace Arche.Lessons.Cosets.Statements.IndexTwoLargestProper

open Subgroup

variable {G : Type*} [Group G]

private theorem finiteProperSubgroupAtMostHalf [Finite G] (H : Subgroup G) (proper : H ≠ ⊤) :
    Nat.card H * 2 ≤ Nat.card G ∧ (Nat.card H * 2 = Nat.card G ↔ H.index = 2) := by
  have two : 2 ≤ H.index := one_lt_index_of_ne_top proper
  rw [← H.card_mul_index]
  refine ⟨Nat.mul_le_mul_left _ two, ?_⟩
  exact ⟨fun eq => (Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := ↥H)) eq).symm,
    fun idx => by rw [idx]⟩

/-- Source: grp.cosets.index-two-largest-proper. -/
theorem indexTwoLargestProper (H : Subgroup G) (proper : H ≠ ⊤) :
    2 ≤ Cardinal.mk (G ⧸ H) ∧
    (∀ [Finite G], Nat.card H * 2 ≤ Nat.card G ∧
      (Nat.card H * 2 = Nat.card G ↔ H.index = 2) ∧
      ((∃ K : Subgroup G, K.index = 2) →
        (H.index = 2 ↔ ∀ K : Subgroup G, K ≠ ⊤ → Nat.card K ≤ Nat.card H))) := by
  have outside : ∃ a : G, a ∉ H := by
    by_contra! h
    exact proper (eq_top_iff.mpr fun x _ => h x)
  obtain ⟨a, ha⟩ := outside
  refine ⟨?_, (fun [Finite G] => ?_)⟩
  · let f : Bool → G ⧸ H := fun b => if b then a else (1 : G)
    have ne : (a : G ⧸ H) ≠ ((1 : G) : G ⧸ H) := fun h =>
      ha (by simpa using QuotientGroup.eq.mp h.symm)
    have inj : Function.Injective f := by
      intro b c eq
      cases b <;> cases c
      · rfl
      · exact (ne eq.symm).elim
      · exact (ne eq).elim
      · rfl
    simpa using Cardinal.lift_mk_le_lift_mk_of_injective inj
  · obtain ⟨bound, eq⟩ := finiteProperSubgroupAtMostHalf H proper
    refine ⟨bound, eq, ?_⟩
    rintro ⟨K, kIndex⟩
    constructor
    · intro idx M mProper
      have mBound := (finiteProperSubgroupAtMostHalf M mProper).1
      have hHalf := eq.mpr idx
      omega
    · intro maximal
      have kProper : K ≠ ⊤ := by
        intro same
        rw [same, index_top] at kIndex
        omega
      have kHalf := (finiteProperSubgroupAtMostHalf K kProper).2.mpr kIndex
      have le := maximal K kProper
      exact eq.mp (by omega)

end Arche.Lessons.Cosets.Statements.IndexTwoLargestProper
