import Arche.Developments.SylowSimpleOrdersWhatANumberForbids.Shared
import Mathlib.GroupTheory.SpecificGroups.Dihedral

namespace Arche.Developments.SylowSimpleOrdersWhatANumberForbids.Check03

open scoped Pointwise
open Shared DihedralGroup

/-- In the group of the twelve symmetries of a hexagon exactly seven elements have order `2` or `4`:
the six reflections and the half turn `r 3`. There are three Sylow `2`-subgroups, each with four
elements, and the half turn lies in all of them, so they do not hold `3 * 3 = 9` such elements. -/
theorem certificate :
    Nat.card (DihedralGroup 6) = 12 ∧
    Nat.card (Sylow 2 (DihedralGroup 6)) = 3 ∧
    (∀ P : Sylow 2 (DihedralGroup 6), Nat.card P = 4 ∧ r 3 ∈ P) ∧
    {g : DihedralGroup 6 | orderOf g = 2 ∨ orderOf g = 4}.ncard = 7 ∧
    {g : DihedralGroup 6 | orderOf g = 2 ∨ orderOf g = 4} =
      insert (r 3) (Set.range sr) := by
  have hG : Nat.card (DihedralGroup 6) = 12 := by rw [DihedralGroup.nat_card]
  have o2 : ∀ g : DihedralGroup 6, orderOf g = 2 ↔ g ^ 2 = 1 ∧ g ≠ 1 := fun g =>
    orderOf_eq_prime_iff
  have no4 : ∀ g : DihedralGroup 6, orderOf g ≠ 4 := by
    intro g h
    have a : g ^ 4 = 1 := h ▸ pow_orderOf_eq_one g
    have b : g ^ 2 ≠ 1 := fun e => by
      have := orderOf_dvd_of_pow_eq_one e
      rw [h] at this
      exact absurd this (by decide)
    clear h
    revert g
    decide
  have set : {g : DihedralGroup 6 | orderOf g = 2 ∨ orderOf g = 4} =
      ((Finset.univ.filter fun g : DihedralGroup 6 => g ^ 2 = 1 ∧ g ≠ 1 : Finset _) :
        Set (DihedralGroup 6)) := by
    ext g
    simp [o2, no4]
  have c2 : ∀ P : Sylow 2 (DihedralGroup 6), Nat.card P = 4 := fun P => by
    simpa using sylowCard (p := 2) (n := 2) (m := 3) (by rw [hG]; rfl) (by decide) P
  have seven : {g : DihedralGroup 6 | orderOf g = 2 ∨ orderOf g = 4}.ncard = 7 := by
    rw [set, Set.ncard_coe_finset]; decide
  have three : Nat.card (Sylow 2 (DihedralGroup 6)) = 3 := by
    have a := allowed (p := 2) (G := DihedralGroup 6)
    rw [hG] at a
    have key : ∀ k ∈ List.range 13, k ∣ 12 → k % 2 = 1 → k = 1 ∨ k = 3 := by decide
    refine (key _ (List.mem_range.mpr (by have := Nat.le_of_dvd (by decide) a.1; omega))
      a.1 a.2).resolve_left fun one => ?_
    obtain ⟨P⟩ := Sylow.nonempty (p := 2) (G := DihedralGroup 6)
    have sub : {g : DihedralGroup 6 | orderOf g = 2 ∨ orderOf g = 4} ⊆ (P : Set _) := by
      rintro g (h | h)
      · exact memOnly one P (k := 1) h
      · exact memOnly one P (k := 2) h
    have le := Set.ncard_le_ncard sub
    rw [seven, ← Nat.card_coe_set_eq] at le
    have : (7 : ℕ) ≤ 4 := le.trans_eq (c2 P)
    omega
  refine ⟨hG, three, fun P => ⟨c2 P, ?_⟩, seven, ?_⟩
  · -- the half turn is central, and it lies in one Sylow subgroup, so in every conjugate
    obtain ⟨Q, hQ⟩ := memSome (p := 2) (k := 1) ((o2 (r 3 : DihedralGroup 6)).mpr (by decide))
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq (DihedralGroup 6) Q P
    have central : ∀ g : DihedralGroup 6, g * r 3 * g⁻¹ = r 3 := by decide
    have m : g * r 3 * g⁻¹ ∈ MulAut.conj g • (Q : Subgroup (DihedralGroup 6)) :=
      Subgroup.smul_mem_pointwise_smul _ (MulAut.conj g) _ hQ
    rw [central g] at m
    exact m
  · rw [set]
    have : (Set.range (sr : ZMod 6 → DihedralGroup 6)) =
        ((Finset.univ.image sr : Finset (DihedralGroup 6)) : Set _) := by simp
    rw [this, ← Finset.coe_insert]
    exact congrArg _ (by decide)

end Arche.Developments.SylowSimpleOrdersWhatANumberForbids.Check03
