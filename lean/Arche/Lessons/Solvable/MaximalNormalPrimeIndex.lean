import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic

/-!
# Maximal normal subgroups of solvable groups have prime index

`grp.solvable.maximal-normal-prime-index.proof-simple-solvable-quotient`.
-/

namespace Arche.Lessons.Solvable.MaximalNormalPrimeIndex

open Subgroup

variable {G : Type*} [Group G]

/-- `M` is a maximal normal subgroup: normal, proper, and with no normal subgroup strictly between
it and the group. -/
def IsMaximalNormal (M : Subgroup G) : Prop :=
  M.Normal ∧ M ≠ ⊤ ∧ ∀ L : Subgroup G, L.Normal → M ≤ L → L = M ∨ L = ⊤

/-- The quotient by a maximal normal subgroup is simple, by the correspondence theorem. -/
lemma isSimpleGroup_quotient {M : Subgroup G} [M.Normal] (h : IsMaximalNormal M) :
    IsSimpleGroup (G ⧸ M) := by
  have hs := QuotientGroup.mk'_surjective M
  have : Nontrivial (G ⧸ M) := QuotientGroup.nontrivial_iff.mpr h.2.1
  refine ⟨fun N hN => ?_⟩
  have le : M ≤ N.comap (QuotientGroup.mk' M) := fun x hx => by
    rw [mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).mpr hx]
    exact N.one_mem
  rw [← map_comap_eq_self_of_surjective hs N]
  rcases h.2.2 _ (hN.comap _) le with e | e
  · left
    rw [e, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
  · right
    rw [e, map_top_of_surjective _ hs]

/-- A simple solvable group, not assumed finite, has prime order
(`grp.solvable.solvable-simple-is-prime-order`). -/
lemma prime_card_of_simple_solvable (Q : Type*) [Group Q] [IsSimpleGroup Q] [Group.IsSolvable Q] :
    (Nat.card Q).Prime := by
  let : CommGroup Q := { ‹Group Q› with mul_comm := IsSimpleGroup.comm_iff_isSolvable.mpr ‹_› }
  exact IsSimpleGroup.prime_card

/-- Certificate for `grp.solvable.maximal-normal-prime-index.proof-simple-solvable-quotient`.
Part 1 is for an arbitrary solvable group, part 2 for a finite non-trivial one. -/
theorem maximal_normal_prime_index (G : Type*) [Group G] [Group.IsSolvable G] :
    (∀ M : Subgroup G, IsMaximalNormal M → M.index.Prime) ∧
      (Finite G → Nontrivial G → ∃ M : Subgroup G, M.Normal ∧ M.index.Prime) := by
  have one : ∀ M : Subgroup G, IsMaximalNormal M → M.index.Prime := fun M h => by
    have := h.1
    have := isSimpleGroup_quotient h
    exact prime_card_of_simple_solvable (G ⧸ M)
  refine ⟨one, fun _ _ => ?_⟩
  -- a proper normal subgroup of largest order
  obtain ⟨M, ⟨hn, hne⟩, hmax⟩ := Set.exists_max_image
    {N : Subgroup G | N.Normal ∧ N ≠ ⊤} (fun N => Nat.card N) (Set.toFinite _)
    ⟨⊥, inferInstance, bot_ne_top⟩
  refine ⟨M, hn, one M ⟨hn, hne, fun L hL le => or_iff_not_imp_right.mpr fun hLt => ?_⟩⟩
  exact (eq_of_le_of_card_ge le (hmax L ⟨hL, hLt⟩)).symm

end Arche.Lessons.Solvable.MaximalNormalPrimeIndex
