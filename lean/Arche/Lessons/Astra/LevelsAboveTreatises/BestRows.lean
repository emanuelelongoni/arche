import Arche.Lessons.Astra.LevelsAboveTreatises.BestFlow
import Arche.Lessons.Astra.LevelsAboveTreatises.BestHalf
import Arche.Lessons.Astra.LevelsAboveTreatises.BestKonig
import Arche.Lessons.Astra.LevelsAboveTreatises.BestLP
import Arche.Lessons.Astra.LevelsAboveTreatises.BestLocal
import Arche.Lessons.Astra.LevelsAboveTreatises.BestNet
import Arche.Lessons.Astra.LevelsAboveTreatises.BestOdd
import Arche.Lessons.Astra.LevelsAboveTreatises.BestPlayers
import Arche.Lessons.Astra.LevelsAboveTreatises.BestThreads
import Arche.Lessons.Astra.LevelsAboveTreatises.BestWall

namespace Arche.Lessons.Astra.LevelsAboveTreatises.BestRows

/- Each row conjoins the exact statements in the proof files. -/
/-- asked#best-current -/
theorem current :
    (type_of% (@BestNet.squeeze)) ∧
    (type_of% (@BestNet.existence)) ∧
    (type_of% (@BestLocal.knot)) ∧
    (type_of% (@BestLocal.loop)) ∧
    (type_of% (@BestNet.meets)) ∧
    (type_of% (@BestNet.localMean)) :=
  ⟨@BestNet.squeeze,
    @BestNet.existence,
    @BestLocal.knot,
    @BestLocal.loop,
    @BestNet.meets,
    @BestNet.localMean⟩

/-- asked#best-flow -/
theorem flow :
    (type_of% (@BestFlow.directed)) ∧
    (type_of% (@BestFlow.undirected)) :=
  ⟨@BestFlow.directed,
    @BestFlow.undirected⟩

/-- asked#best-halves -/
theorem halves :
    (type_of% (@BestHalf.triangle)) ∧
    (type_of% (@BestHalf.inequality)) ∧
    (type_of% (@BestOdd.bare)) :=
  ⟨@BestHalf.triangle,
    @BestHalf.inequality,
    @BestOdd.bare⟩

/-- asked#best-konig -/
theorem konig :
    (type_of% (@BestKonig.certificate)) :=
  @BestKonig.certificate

/-- asked#best-line -/
theorem line :
    (type_of% (@BestNet.line)) :=
  @BestNet.line

/-- asked#best-players -/
theorem players :
    (type_of% (@BestPlayers.certificate)) :=
  @BestPlayers.certificate

/-- asked#best-threads -/
theorem threads :
    (type_of% (@BestThreads.certificate)) :=
  @BestThreads.certificate

/-- asked#best-trust -/
theorem trust :
    (type_of% (@BestLP.certificate)) ∧
    (type_of% (@BestHalf.meet)) ∧
    (type_of% (@BestOdd.attained)) :=
  ⟨@BestLP.certificate,
    @BestHalf.meet,
    @BestOdd.attained⟩

/-- asked#best-wall -/
theorem wall :
    (type_of% (@BestWall.rope)) ∧
    (type_of% (@BestWall.separate)) :=
  ⟨@BestWall.rope,
    @BestWall.separate⟩

end Arche.Lessons.Astra.LevelsAboveTreatises.BestRows
