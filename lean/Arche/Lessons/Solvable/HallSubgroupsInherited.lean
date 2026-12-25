import Arche.Lessons.Solvable.ClimbAChiefSeries
import Mathlib.Tactic

/-!
# Hall subgroups pass to normal subgroups and quotients

`grp.solvable.hall-subgroups-in-normal-subgroups-and-quotients.proof-the-index-divides-the-index`.
-/

namespace Arche.Lessons.Solvable.HallSubgroupsInherited

open Subgroup ClimbAChiefSeries

variable {G : Type*} [Group G]

lemma card_mul_relIndex {A B : Subgroup G} (h : A ≤ B) :
    Nat.card A * A.relIndex B = Nat.card B := by
  rw [← relIndex_bot_left, ← relIndex_bot_left, relIndex_mul_relIndex _ _ _ bot_le h]

/-- `[M : H ∩ M] = [HM : H]`, by the product formula: both sides times `|H| |H ∩ M|` are
`|H| |M|`. -/
lemma index_inf_eq [Finite G] (H M : Subgroup G) [M.Normal] :
    H.relIndex M = H.relIndex (H ⊔ M) := by
  -- the product formula, in the form `|HM| |H ∩ M| = |H| |M|`
  have product : Nat.card (H ⊔ M : Subgroup G) * Nat.card (H ⊓ M : Subgroup G) =
      Nat.card H * Nat.card M := by
    have h1 := card_mul_relIndex (A := M) (B := H ⊔ M) le_sup_right
    have h2 := card_mul_relIndex (A := H ⊓ M) (B := H) inf_le_left
    rw [relIndex_sup_right] at h1
    rw [inf_relIndex_left] at h2
    rw [← h1, ← h2]
    ring
  have h3 := card_mul_relIndex (A := H) (B := H ⊔ M) le_sup_left
  have h4 := card_mul_relIndex (A := H ⊓ M) (B := M) inf_le_right
  rw [inf_relIndex_right] at h4
  have pos : 0 < Nat.card H * Nat.card (H ⊓ M : Subgroup G) :=
    Nat.mul_pos Nat.card_pos Nat.card_pos
  refine Nat.eq_of_mul_eq_mul_left pos ?_
  calc _ = Nat.card H * Nat.card M := by rw [mul_assoc, h4]
    _ = _ := by rw [← product, ← h3]; ring

/-- `[M : H ∩ M]` and `[G : HM]` divide `[G : H]`, since `[G : H] = [G : HM] [HM : H]`. -/
lemma index_eq [Finite G] (H M : Subgroup G) [M.Normal] :
    H.relIndex M * (H ⊔ M).index = H.index := by
  rw [index_inf_eq, relIndex_mul_index le_sup_left]

/-- `|HM/M| = [H : H ∩ M]`, by the second isomorphism theorem. -/
lemma card_image (H M : Subgroup G) [M.Normal] :
    Nat.card (H.map (QuotientGroup.mk' M)) = M.relIndex H := by
  rw [← relIndex_ker, QuotientGroup.ker_mk']

/-- `[G/M : HM/M] = [G : HM]`. -/
lemma index_image (H M : Subgroup G) [M.Normal] :
    (H.map (QuotientGroup.mk' M)).index = (H ⊔ M).index := by
  rw [← index_comap_of_surjective _ (QuotientGroup.mk'_surjective M), comap_map_eq,
    QuotientGroup.ker_mk']

lemma isHall_inherited [Finite G] {π : Set ℕ} {H : Subgroup G} (hH : IsHall π H) (M : Subgroup G)
    [M.Normal] : IsHall π (H.subgroupOf M) ∧ IsHall π (H.map (QuotientGroup.mk' M)) := by
  refine ⟨⟨fun p hp hd => hH.1 p hp (hd.trans ?_), fun p hp hd => hH.2 p hp (hd.trans ?_)⟩,
    ⟨fun p hp hd => hH.1 p hp (hd.trans ?_), fun p hp hd => hH.2 p hp (hd.trans ?_)⟩⟩
  · rw [← card_map_of_injective M.subtype_injective, subgroupOf_map_subtype]
    exact card_dvd_of_le inf_le_left
  · exact Dvd.intro _ (index_eq H M)
  · rw [card_image]
    exact (M.subgroupOf H).index_dvd_card
  · rw [index_image]
    exact Dvd.intro_left _ (index_eq H M)

/-- A subgroup of order coprime to its index is a Hall subgroup for the primes that divide its
order. -/
lemma isHall_primes {H : Subgroup G} (h : (Nat.card H).Coprime H.index) :
    IsHall {p | p ∣ Nat.card H} H :=
  ⟨fun _ _ hd => hd, fun _ hp hd hm => Nat.not_coprime_of_dvd_of_dvd hp.one_lt hm hd h⟩

lemma IsHall.coprime {π : Set ℕ} {H : Subgroup G} (h : IsHall π H) :
    (Nat.card H).Coprime H.index :=
  Nat.coprime_of_dvd fun p hp h1 h2 => h.2 p hp h2 (h.1 p hp h1)

/-- Certificate for
`grp.solvable.hall-subgroups-in-normal-subgroups-and-quotients.proof-the-index-divides-the-index`. -/
theorem hall_inherited [Finite G] (M : Subgroup G) [M.Normal] :
    (∀ (π : Set ℕ) (H : Subgroup G), IsHall π H →
      IsHall π (H.subgroupOf M) ∧ IsHall π (H.map (QuotientGroup.mk' M))) ∧
    ∀ N : Subgroup G, N.Normal → (Nat.card N).Coprime N.index →
      ((N.subgroupOf M).Normal ∧ (Nat.card (N.subgroupOf M)).Coprime (N.subgroupOf M).index) ∧
      ((N.map (QuotientGroup.mk' M)).Normal ∧
        (Nat.card (N.map (QuotientGroup.mk' M))).Coprime (N.map (QuotientGroup.mk' M)).index) := by
  refine ⟨fun π H hH => isHall_inherited hH M, fun N hN co => ?_⟩
  obtain ⟨h1, h2⟩ := isHall_inherited (isHall_primes co) M
  exact ⟨⟨hN.subgroupOf M, IsHall.coprime h1⟩,
    ⟨hN.map _ (QuotientGroup.mk'_surjective M), IsHall.coprime h2⟩⟩

end Arche.Lessons.Solvable.HallSubgroupsInherited
