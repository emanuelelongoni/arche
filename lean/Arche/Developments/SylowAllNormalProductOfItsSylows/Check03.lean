import Arche.Developments.SylowSimpleOrdersWhatANumberForbids.Shared
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

namespace Arche.Developments.SylowAllNormalProductOfItsSylows.Check03

open Subgroup Arche.Developments.SylowSimpleOrdersWhatANumberForbids.Shared

/-- The number of Sylow `p`-subgroups of a normal subgroup `N` is the index in the whole group of
the normaliser of one of them. -/
theorem indexOfNormaliser {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal] {p : ℕ}
    [Fact p.Prime] (P : Sylow p N) :
    (normalizer ((P : Subgroup N).map N.subtype : Set G)).index = Nat.card (Sylow p N) := by
  have le : (P : Subgroup N).map N.subtype ≤ N := map_subtype_le _
  have back : ((P : Subgroup N).map N.subtype).subgroupOf N = P :=
    comap_map_eq_self_of_injective N.subtype_injective _
  have inside : (normalizer ((P : Subgroup N).map N.subtype : Set G)).subgroupOf N =
      normalizer ((P : Subgroup N) : Set N) := by
    have := subgroupOf_normalizer_eq le
    rwa [back] at this
  -- the Frattini argument: the index does not change when both are cut down to `N`
  have whole := P.normalizer_sup_eq_top
  have idx : ∀ M : Subgroup G, M ⊔ N = ⊤ → M.index = M.relIndex N := by
    intro M hM
    have a := M.relIndex_mul_index (K := ⊤) le_top
    have b := inf_relIndex_right M N
    have c := relIndex_sup_right (H := M) (K := N)
    rw [hM, relIndex_top_right] at c
    -- |G| = [M : M ⊓ N] ⋅ ... computed in two ways through `M ⊓ N`
    have d := relIndex_mul_index (inf_le_left : M ⊓ N ≤ M)
    have e := relIndex_mul_index (inf_le_right : M ⊓ N ≤ N)
    rw [inf_relIndex_left, ← c] at d
    rw [b, mul_comm] at e
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero index_ne_zero_of_finite) (d.trans e.symm)
  rw [idx _ whole, P.card_eq_index_normalizer]
  exact congrArg Subgroup.index inside

/-- The even permutations of five things, inside all of them. -/
abbrev A₅ : Subgroup (Equiv.Perm (Fin 5)) := alternatingGroup (Fin 5)

/-- `A₅` has six Sylow `5`-subgroups, and the normaliser in `S₅` of each of them consists of `20`
permutations, of which `10` are even (the normaliser in `A₅` has `10` elements). -/
theorem certificate :
    A₅.Normal ∧
    Nat.card (Sylow 5 A₅) = 6 ∧
    ∀ P : Sylow 5 A₅,
      Nat.card (normalizer
        ((P : Subgroup A₅).map A₅.subtype : Set (Equiv.Perm (Fin 5)))) = 20 ∧
      Nat.card (normalizer ((P : Subgroup A₅) : Set A₅)) = 10 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hA : Nat.card A₅ = 60 := by
    rw [nat_card_alternatingGroup, Nat.card_fin]; rfl
  have hS : Nat.card (Equiv.Perm (Fin 5)) = 120 := by rw [Nat.card_perm, Nat.card_fin]; rfl
  have simple : IsSimpleGroup A₅ :=
    alternatingGroup.isSimpleGroup (by simp)
  have c5 : ∀ P : Sylow 5 A₅, Nat.card P = 5 := fun P => by
    simpa using sylowCard (p := 5) (n := 1) (m := 12) (by rw [hA]; rfl) (by decide) P
  have six : Nat.card (Sylow 5 A₅) = 6 := by
    have a := allowed (p := 5) (G := A₅)
    rw [hA] at a
    have several := severalOfSimple (G := A₅) (p := 5) (hA ▸ by decide)
      fun P e => by rw [c5 P, hA] at e; omega
    have key : ∀ k ∈ List.range 61, k ∣ 60 → k % 5 = 1 → 1 < k → k = 6 := by decide
    exact key _ (List.mem_range.mpr (by have := Nat.le_of_dvd (by decide) a.1; omega)) a.1 a.2
      several
  refine ⟨inferInstance, six, fun P => ⟨?_, ?_⟩⟩
  · have h := index_mul_card (normalizer
      ((P : Subgroup A₅).map A₅.subtype : Set (Equiv.Perm (Fin 5))))
    rw [indexOfNormaliser, six, hS] at h
    omega
  · have h := normaliserCard P
    rw [six, hA] at h
    change 6 * Nat.card (normalizer ((P : Subgroup A₅) : Set A₅)) = 60 at h
    omega

end Arche.Developments.SylowAllNormalProductOfItsSylows.Check03
