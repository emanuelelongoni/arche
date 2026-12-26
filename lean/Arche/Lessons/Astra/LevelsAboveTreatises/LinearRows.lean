import Arche.Lessons.Astra.LevelsAboveTreatises.LinearAxes
import Arche.Lessons.Astra.LevelsAboveTreatises.LinearBack
import Arche.Lessons.Astra.LevelsAboveTreatises.LinearBox
import Arche.Lessons.Astra.LevelsAboveTreatises.LinearChances
import Arche.Lessons.Astra.LevelsAboveTreatises.LinearGraphs
import Arche.Lessons.Astra.LevelsAboveTreatises.LinearKept
import Arche.Lessons.Astra.LevelsAboveTreatises.LinearOwn
import Arche.Lessons.Astra.LevelsAboveTreatises.LinearPerron
import Arche.Lessons.Astra.LevelsAboveTreatises.LinearPhysics
import Arche.Lessons.Astra.LevelsAboveTreatises.LinearRings
import Arche.Lessons.Astra.LevelsAboveTreatises.LinearRods

namespace Arche.Lessons.Astra.LevelsAboveTreatises.LinearRows

/- Each row conjoins the exact statements in the proof files. -/
/-- asked#linear-around -/
theorem around :
    (type_of% (@LinearRings.singular)) ∧
    (type_of% (@LinearRings.attainable)) ∧
    (type_of% (@LinearRings.count)) ∧
    (type_of% (@LinearRings.polynomial)) ∧
    (type_of% (@LinearPhysics.finite)) ∧
    (type_of% (@LinearPhysics.position)) ∧
    (type_of% (@LinearPhysics.momentum)) ∧
    (type_of% (@LinearPhysics.commutator)) ∧
    (type_of% (@LinearGraphs.different)) ∧
    (type_of% (@LinearGraphs.same)) :=
  ⟨@LinearRings.singular,
    @LinearRings.attainable,
    @LinearRings.count,
    @LinearRings.polynomial,
    @LinearPhysics.finite,
    @LinearPhysics.position,
    @LinearPhysics.momentum,
    @LinearPhysics.commutator,
    @LinearGraphs.different,
    @LinearGraphs.same⟩

/-- asked#linear-axes -/
theorem axes :
    (type_of% (@LinearAxes.cubic)) ∧
    (type_of% (@LinearAxes.invariants)) ∧
    (type_of% (@LinearAxes.coordinates)) ∧
    (type_of% (@LinearAxes.line)) ∧
    (type_of% (@LinearAxes.not_diagonal)) ∧
    (type_of% (@LinearAxes.similar)) :=
  ⟨@LinearAxes.cubic,
    @LinearAxes.invariants,
    @LinearAxes.coordinates,
    @LinearAxes.line,
    @LinearAxes.not_diagonal,
    @LinearAxes.similar⟩

/-- asked#linear-back -/
theorem back :
    (type_of% (@LinearBack.back)) :=
  @LinearBack.back

/-- asked#linear-box -/
theorem box :
    (type_of% (@LinearBox.volumes)) ∧
    (type_of% (@LinearBox.cramer)) ∧
    (type_of% (@LinearBox.first)) ∧
    (type_of% (@LinearBox.plane)) :=
  ⟨@LinearBox.volumes,
    @LinearBox.cramer,
    @LinearBox.first,
    @LinearBox.plane⟩

/-- asked#linear-chances -/
theorem chances :
    (type_of% (@LinearChances.rows)) ∧
    (type_of% (@LinearChances.powers)) ∧
    (type_of% (@LinearChances.chances)) ∧
    (type_of% (@LinearPerron.perron)) :=
  ⟨@LinearChances.rows,
    @LinearChances.powers,
    @LinearChances.chances,
    @LinearPerron.perron⟩

/-- asked#linear-kept -/
theorem kept :
    (type_of% (@LinearKept.kept)) ∧
    (type_of% (@LinearKept.independent)) ∧
    (type_of% (@LinearKept.span)) ∧
    (type_of% (@LinearKept.volume)) ∧
    (type_of% (@LinearKept.eigenvalues)) ∧
    (type_of% (@LinearKept.powers)) ∧
    (type_of% (@LinearKept.limit)) :=
  ⟨@LinearKept.kept,
    @LinearKept.independent,
    @LinearKept.span,
    @LinearKept.volume,
    @LinearKept.eigenvalues,
    @LinearKept.powers,
    @LinearKept.limit⟩

/-- asked#linear-own -/
theorem own :
    (type_of% (@LinearOwn.factors)) ∧
    (type_of% (@LinearOwn.own)) ∧
    (type_of% (@LinearOwn.inverse)) :=
  ⟨@LinearOwn.factors,
    @LinearOwn.own,
    @LinearOwn.inverse⟩

/-- asked#linear-rods -/
theorem rods :
    (type_of% (@LinearRods.board)) ∧
    (type_of% (@LinearRods.rods)) :=
  ⟨@LinearRods.board,
    @LinearRods.rods⟩

end Arche.Lessons.Astra.LevelsAboveTreatises.LinearRows
