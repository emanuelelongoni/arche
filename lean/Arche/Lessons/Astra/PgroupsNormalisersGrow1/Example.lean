import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Data.ZMod.QuotientGroup

/-! The warning in grp.pgroups.subgroups-subnormal. -/

namespace Arche.Lessons.Astra.PgroupsNormalisersGrow1.Example

open DihedralGroup Subgroup

def Warning : Prop :=
  Nat.card (DihedralGroup 8) = 16 ∧
    ∃ H : Subgroup (DihedralGroup 8), Nat.card H = 2 ∧
      ¬ ∃ K : Subgroup (DihedralGroup 8), K.Normal ∧ Nat.card K = 4 ∧ H ≤ K

/-- Four conjugates of the reflection, followed by the identity. -/
private def five (i : Fin 5) : DihedralGroup 8 :=
  if i = 4 then 1 else r i.val * sr 0 * (r i.val)⁻¹

theorem example_valid : Warning := by
  refine ⟨DihedralGroup.nat_card, zpowers (sr 0), ?_, ?_⟩
  · rw [Nat.card_zpowers, orderOf_sr]
  · rintro ⟨K,hK,card,le⟩
    have hs : sr 0 ∈ K := le (mem_zpowers _)
    have contains (i : Fin 5) : five i ∈ K := by
      unfold five
      split
      · exact K.one_mem
      · exact hK.conj_mem _ hs _
    have inj : ∀ i j : Fin 5, five i = five j → i = j := by decide
    have bound := Nat.card_le_card_of_injective (fun i => (⟨five i,contains i⟩ : K))
      (fun i j he => inj i j (congrArg Subtype.val he))
    rw [Nat.card_fin, card] at bound
    exact (by decide : ¬ 5 ≤ 4) bound

end Arche.Lessons.Astra.PgroupsNormalisersGrow1.Example
