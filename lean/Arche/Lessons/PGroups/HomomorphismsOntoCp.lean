import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic

/-!
# Homomorphisms of a finite `p`-group onto the cyclic group of order `p`
-/

namespace Arche.Lessons.PGroups.HomomorphismsOntoCp

open Subgroup

variable {p : ℕ} [hp : Fact p.Prime] {G : Type*} [Group G]

/-- The quoted theorem on maximal subgroups: they are the subgroups of index `p`, and are normal. -/
theorem maximal_iff [Finite G] (hG : IsPGroup p G) (M : Subgroup G) :
    IsCoatom M ↔ M.Normal ∧ M.index = p := by
  have := hG.isNilpotent
  exact ⟨fun h => ⟨NormalizerCondition.normal_of_coatom _ Group.normalizerCondition_of_isNilpotent h,
    hG.isCoatom_iff_index_eq_prime.1 h⟩, fun h => hG.isCoatom_iff_index_eq_prime.2 h.2⟩

/-- Part 1. -/
theorem exists_normal_index [Finite G] (hG : IsPGroup p G) {H : Subgroup G} (hH : H ≠ ⊤) :
    ∃ M : Subgroup G, H ≤ M ∧ M.Normal ∧ M.index = p := by
  obtain ⟨M, hM, le⟩ := (eq_top_or_exists_le_coatom H).resolve_left hH
  exact ⟨M, le, (maximal_iff hG M).1 hM⟩

/-- The quotient map of a normal subgroup `M` of index `p`, followed by an isomorphism of `G/M`
with `C_p`. -/
theorem exists_surjection (M : Subgroup G) [M.Normal] (hM : M.index = p) :
    ∃ f : G →* Multiplicative (ZMod p), Function.Surjective f ∧ f.ker = M := by
  have card : Nat.card (G ⧸ M) = p := hM
  have : IsCyclic (G ⧸ M) := isCyclic_of_prime_card card
  have θ : G ⧸ M ≃* Multiplicative (ZMod p) := mulEquivOfCyclicCardEq (by
    rw [card, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod])
  refine ⟨θ.toMonoidHom.comp (QuotientGroup.mk' M),
    θ.surjective.comp (QuotientGroup.mk'_surjective M), ?_⟩
  ext g
  change θ (g : G ⧸ M) = 1 ↔ _
  rw [EmbeddingLike.map_eq_one_iff, QuotientGroup.eq_one_iff]

theorem index_ker {f : G →* Multiplicative (ZMod p)} (hf : Function.Surjective f) :
    f.ker.index = p := by
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.2 hf, card_top,
    Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- Certificate for
`grp.pgroups.homomorphism-onto-c-p.proof-quotient-by-a-maximal-subgroup-above-h`. -/
theorem quotient_by_a_maximal_subgroup [Finite G] (hG : IsPGroup p G) :
    (∀ H : Subgroup G, H ≠ ⊤ → ∃ M : Subgroup G, H ≤ M ∧ M.Normal ∧ M.index = p) ∧
    (Nontrivial G →
      (∃ f : G →* Multiplicative (ZMod p), Function.Surjective f) ∧
      ∀ H : Subgroup G, H ≠ ⊤ →
        ∃ f : G →* Multiplicative (ZMod p), Function.Surjective f ∧ H ≤ f.ker) ∧
    ∀ M : Subgroup G, ((M.Normal ∧ M.index = p) ↔ IsCoatom M) ∧
      (IsCoatom M ↔ ∃ f : G →* Multiplicative (ZMod p), Function.Surjective f ∧ f.ker = M) := by
  have onto (H : Subgroup G) (hH : H ≠ ⊤) :
      ∃ f : G →* Multiplicative (ZMod p), Function.Surjective f ∧ H ≤ f.ker := by
    obtain ⟨M, le, nor, idx⟩ := exists_normal_index hG hH
    obtain ⟨f, hf, ker⟩ := exists_surjection M idx
    exact ⟨f, hf, le.trans ker.ge⟩
  refine ⟨fun H => exists_normal_index hG, fun nt => ⟨?_, onto⟩,
    fun M => ⟨(maximal_iff hG M).symm, ?_, ?_⟩⟩
  · obtain ⟨f, hf, -⟩ := onto ⊥ bot_ne_top
    exact ⟨f, hf⟩
  · intro h
    obtain ⟨nor, idx⟩ := (maximal_iff hG M).1 h
    exact exists_surjection M idx
  · rintro ⟨f, hf, rfl⟩
    exact (maximal_iff hG _).2 ⟨inferInstance, index_ker hf⟩

end Arche.Lessons.PGroups.HomomorphismsOntoCp
