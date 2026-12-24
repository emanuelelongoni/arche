import Arche.Developments.SylowSimpleOrdersWhatANumberForbids.Shared
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity

namespace Arche.Developments.SylowOrderSixtyOnlyOneSimpleGroup.Check04

open Subgroup Arche.Developments.SylowSimpleOrdersWhatANumberForbids.Shared

/-- A simple group of order `360` acts on the cosets of a subgroup of index `k > 1` by even
permutations, and only the identity leaves them all in place, so `360` divides `k! / 2`. The least
`k > 1` with this property is `6`: for `k = 5` the number is `60`, for `k = 6` it is `360`. If the
index is `6`, the group is isomorphic to `A₆`; and `A₆` is a simple group of order `360` with a
subgroup of index `6`, so the bound is attained. -/
theorem certificate :
    (∀ (G : Type*) [Group G] [IsSimpleGroup G], Nat.card G = 360 →
      ∀ H : Subgroup G, 1 < H.index → 360 ∣ H.index.factorial / 2 ∧ 6 ≤ H.index ∧
        (H.index = 6 → Nonempty (G ≃* alternatingGroup (Fin 6)))) ∧
    IsLeast {k : ℕ | 1 < k ∧ 360 ∣ k.factorial / 2} 6 ∧
    Nat.factorial 5 / 2 = 60 ∧ Nat.factorial 6 / 2 = 360 ∧
    (IsSimpleGroup (alternatingGroup (Fin 6)) ∧ Nat.card (alternatingGroup (Fin 6)) = 360 ∧
      ∃ H : Subgroup (alternatingGroup (Fin 6)), H.index = 6) := by
  have least : ∀ k, 1 < k → 360 ∣ k.factorial / 2 → 6 ≤ k := by
    intro k h d
    by_contra! lt
    interval_cases k <;> exact absurd d (by decide)
  have c6 : Nat.card (alternatingGroup (Fin 6)) = 360 := by
    rw [nat_card_alternatingGroup, Nat.card_fin]; rfl
  refine ⟨fun G _ _ hG H h => ?_, ⟨⟨by decide, by decide⟩, fun k hk => least k hk.1 hk.2⟩,
    by decide, by decide, alternatingGroup.isSimpleGroup (by simp), c6, ?_⟩
  · classical
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    let := Fintype.ofFinite (G ⧸ H)
    have : Nontrivial (G ⧸ H) := Finite.one_lt_card_iff_nontrivial.mp (by rwa [← index_eq_card])
    let f : G →* alternatingGroup (G ⧸ H) :=
      (MulAction.toPermHom G (G ⧸ H)).codRestrict _ (cosetsEven (by omega) H)
    have inj : Function.Injective f := fun a b e =>
      cosetsFaithful H h (congrArg Subtype.val e)
    have d := card_dvd_of_injective f inj
    rw [nat_card_alternatingGroup, ← index_eq_card, hG] at d
    refine ⟨d, least _ h d, fun six => ?_⟩
    have e : G ⧸ H ≃ Fin 6 := Finite.equivFinOfCardEq (by rw [← index_eq_card, six])
    have bij : Function.Bijective f := (Nat.bijective_iff_injective_and_card f).mpr
      ⟨inj, by rw [hG, nat_card_alternatingGroup, ← index_eq_card, six]; rfl⟩
    exact ⟨(MulEquiv.ofBijective f bij).trans e.altCongrHom⟩
  · have := alternatingGroup.isPretransitive_of_three_le_card (Fin 6) (by simp)
    exact ⟨MulAction.stabilizer _ (0 : Fin 6), by
      rw [MulAction.index_stabilizer_of_transitive, Nat.card_fin]⟩

end Arche.Developments.SylowOrderSixtyOnlyOneSimpleGroup.Check04
