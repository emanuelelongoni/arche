import Arche.Lessons.Astra.LevelsAboveTreatises.GroupsApart
import Arche.Lessons.Astra.LevelsAboveTreatises.GroupsAround
import Arche.Lessons.Astra.LevelsAboveTreatises.GroupsBack
import Arche.Lessons.Astra.LevelsAboveTreatises.GroupsSylow
import Arche.Lessons.Astra.LevelsAboveTreatises.GroupsValues
import Arche.Lessons.Astra.LevelsAboveTreatises.GroupsVectors

namespace Arche.Lessons.Astra.LevelsAboveTreatises.GroupsRows

/- Each row conjoins the exact statements in the proof files. -/
/-- asked#groups-apart -/
theorem apart :
    (type_of% (@GroupsApart.series)) ∧
    (type_of% (@GroupsApart.five)) ∧
    (type_of% (@GroupsApart.minimum)) :=
  ⟨@GroupsApart.series,
    @GroupsApart.five,
    @GroupsApart.minimum⟩

/-- asked#groups-around -/
theorem around :
    (type_of% (@GroupsAround.halfTurn)) ∧
    (type_of% (@GroupsAround.necklaces)) :=
  ⟨@GroupsAround.halfTurn,
    @GroupsAround.necklaces⟩

/-- asked#groups-back -/
theorem back :
    (type_of% (@GroupsBack.points)) ∧
    (type_of% (@GroupsBack.pointMoves)) ∧
    (type_of% (@GroupsBack.blocksAll)) ∧
    (type_of% (@GroupsBack.blockMoves)) ∧
    (type_of% (@GroupsBack.valueStabilizer)) :=
  ⟨@GroupsBack.points,
    @GroupsBack.pointMoves,
    @GroupsBack.blocksAll,
    @GroupsBack.blockMoves,
    @GroupsBack.valueStabilizer⟩

/-- asked#groups-sylow -/
theorem sylow :
    (type_of% (@GroupsSylow.subgroups)) :=
  @GroupsSylow.subgroups

/-- asked#groups-values -/
theorem values :
    (type_of% (@GroupsValues.divides)) ∧
    (type_of% (@GroupsValues.three)) ∧
    (type_of% (@GroupsValues.eight)) ∧
    (type_of% (@GroupsValues.blocks)) ∧
    (type_of% (@GroupsValues.moves)) :=
  ⟨@GroupsValues.divides,
    @GroupsValues.three,
    @GroupsValues.eight,
    @GroupsValues.blocks,
    @GroupsValues.moves⟩

/-- asked#groups-vectors -/
theorem vectors :
    (type_of% (@GroupsVectors.tetrahedron)) ∧
    (type_of% (@GroupsVectors.action)) ∧
    (type_of% (@GroupsVectors.traces)) ∧
    (type_of% (@GroupsVectors.realTrace)) ∧
    (type_of% (@GroupsVectors.irreducible)) ∧
    (type_of% (@GroupsVectors.noLineOrPlane)) :=
  ⟨@GroupsVectors.tetrahedron,
    @GroupsVectors.action,
    @GroupsVectors.traces,
    @GroupsVectors.realTrace,
    @GroupsVectors.irreducible,
    @GroupsVectors.noLineOrPlane⟩

end Arche.Lessons.Astra.LevelsAboveTreatises.GroupsRows
