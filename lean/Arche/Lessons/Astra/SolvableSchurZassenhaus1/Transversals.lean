import Arche.Lessons.Solvable.ClimbAChiefSeries

namespace Arche.Lessons.Astra.SolvableSchurZassenhaus1.Transversals

open Subgroup MulAction

variable {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal] [IsMulCommutative N]

/-- Transitivity and freeness on the difference classes follow from invertibility
of the index power map. Every complement occurs as a stabilizer. -/
theorem certificate (co : (Nat.card N).Coprime N.index) :
    (∃ H, N.IsComplement' H) ∧
    ∀ H K : Subgroup G, N.IsComplement' H → N.IsComplement' K →
      ∃ n : N, H.map (MulAut.conj (n : G)).toMonoidHom = K := by
  refine ⟨⟨stabilizer G (default : N.QuotientDiff), isComplement'_stabilizer_of_coprime co⟩, ?_⟩
  intro H K hH hK
  obtain ⟨α, rfl⟩ := Arche.Lessons.Solvable.ClimbAChiefSeries.complement_eq_stabilizer co hH
  obtain ⟨β, rfl⟩ := Arche.Lessons.Solvable.ClimbAChiefSeries.complement_eq_stabilizer co hK
  obtain ⟨n, rfl⟩ := Subgroup.exists_smul_eq co α β
  exact ⟨n, (stabilizer_smul_eq_stabilizer_map_conj (n : G) α).symm⟩

end Arche.Lessons.Astra.SolvableSchurZassenhaus1.Transversals
