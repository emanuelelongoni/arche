import Mathlib.GroupTheory.SchurZassenhaus

namespace Arche.Lessons.Astra.SolvableSchurZassenhaus1.Transversals

open Subgroup MulAction

variable {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal] [IsMulCommutative N]

/-- Inverting all representatives converts the left translation in the proof into
Mathlib's right translation by the inverse on transversals. Inversion preserves H. -/
private theorem fixes_class (co : (Nat.card N).Coprime N.index)
    {H : Subgroup G} (h : N.IsComplement' H) : ∃ α : N.QuotientDiff, H = stabilizer G α := by
  let T : N.LeftTransversal := ⟨H, h.symm⟩
  let α : N.QuotientDiff := Quotient.mk'' T
  have le : H ≤ stabilizer G α := by
    intro x hx
    change (Quotient.mk'' (MulOpposite.op x⁻¹ • T) : N.QuotientDiff) = Quotient.mk'' T
    exact congrArg Quotient.mk'' (Subtype.ext (op_smul_coe_set (H.inv_mem hx)))
  have split : N.IsComplement' (stabilizer G α) := isComplement'_stabilizer_of_coprime co
  exact ⟨α, eq_of_le_of_card_ge le (split.symm.index_eq_card.symm.trans h.symm.index_eq_card).le⟩

/-- Transitivity and freeness on the difference classes follow from invertibility
of the index power map. Every complement occurs as a stabilizer. -/
theorem certificate (co : (Nat.card N).Coprime N.index) :
    (∃ H, N.IsComplement' H) ∧
    ∀ H K : Subgroup G, N.IsComplement' H → N.IsComplement' K →
      ∃ n : N, H.map (MulAut.conj (n : G)).toMonoidHom = K := by
  refine ⟨⟨stabilizer G (default : N.QuotientDiff), isComplement'_stabilizer_of_coprime co⟩, ?_⟩
  intro H K hH hK
  obtain ⟨α, rfl⟩ := fixes_class N co hH
  obtain ⟨β, rfl⟩ := fixes_class N co hK
  obtain ⟨n, rfl⟩ := Subgroup.exists_smul_eq co α β
  exact ⟨n, (stabilizer_smul_eq_stabilizer_map_conj (n : G) α).symm⟩

end Arche.Lessons.Astra.SolvableSchurZassenhaus1.Transversals
