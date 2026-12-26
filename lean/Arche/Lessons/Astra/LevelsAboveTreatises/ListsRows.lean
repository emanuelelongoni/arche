import Arche.Lessons.Astra.LevelsAboveTreatises.Balls
import Arche.Lessons.Astra.LevelsAboveTreatises.Coins
import Arche.Lessons.Astra.LevelsAboveTreatises.CountsChain
import Arche.Lessons.Astra.LevelsAboveTreatises.CountsFork
import Arche.Lessons.Astra.LevelsAboveTreatises.Ends
import Arche.Lessons.Astra.LevelsAboveTreatises.EndsArms
import Arche.Lessons.Astra.LevelsAboveTreatises.Exceptional6
import Arche.Lessons.Astra.LevelsAboveTreatises.Exceptional7
import Arche.Lessons.Astra.LevelsAboveTreatises.Exceptional8
import Arche.Lessons.Astra.LevelsAboveTreatises.Excess
import Arche.Lessons.Astra.LevelsAboveTreatises.Lengths
import Arche.Lessons.Astra.LevelsAboveTreatises.Moves
import Arche.Lessons.Astra.LevelsAboveTreatises.Nets
import Arche.Lessons.Astra.LevelsAboveTreatises.PicturesBound
import Arche.Lessons.Astra.LevelsAboveTreatises.PicturesCounts
import Arche.Lessons.Astra.LevelsAboveTreatises.PicturesLabels
import Arche.Lessons.Astra.LevelsAboveTreatises.PicturesLines
import Arche.Lessons.Astra.LevelsAboveTreatises.PicturesMaps
import Arche.Lessons.Astra.LevelsAboveTreatises.Poles
import Arche.Lessons.Astra.LevelsAboveTreatises.Scale

namespace Arche.Lessons.Astra.LevelsAboveTreatises.ListsRows

/- Each row conjoins the exact statements in the proof files. -/
/-- asked#lists-area -/
theorem area :
    (type_of% (@Excess.certificate)) :=
  @Excess.certificate

/-- asked#lists-balanced -/
theorem balanced :
    (type_of% (@Nets.balance)) :=
  @Nets.balance

/-- asked#lists-balls -/
theorem balls :
    (type_of% (@Coins.bound)) ∧
    (type_of% (@Coins.six)) ∧
    (type_of% (@Balls.nearest)) :=
  ⟨@Coins.bound,
    @Coins.six,
    @Balls.nearest⟩

/-- asked#lists-ends -/
theorem ends :
    (type_of% (@EndsArms.arm)) ∧
    (type_of% (@EndsArms.hinge)) ∧
    (type_of% (@EndsArms.classification)) ∧
    (type_of% (@Ends.invariant)) ∧
    (type_of% (@Ends.termination)) :=
  ⟨@EndsArms.arm,
    @EndsArms.hinge,
    @EndsArms.classification,
    @Ends.invariant,
    @Ends.termination⟩

/-- asked#lists-left -/
theorem left :
    (type_of% (@Nets.excluded)) ∧
    (type_of% (@Nets.fractions)) :=
  ⟨@Nets.excluded,
    @Nets.fractions⟩

/-- asked#lists-mckay -/
theorem mckay :
    (type_of% (@Nets.matrices)) :=
  @Nets.matrices

/-- asked#lists-moves -/
theorem moves :
    (type_of% (@CountsChain.chain)) ∧
    (type_of% (@Moves.roots)) ∧
    (type_of% (@Moves.exchange)) ∧
    (type_of% (@Moves.double)) ∧
    (type_of% (@Moves.legal)) ∧
    (type_of% (@Moves.tally)) ∧
    (type_of% (@Moves.start)) ∧
    (type_of% (@Moves.length)) ∧
    (type_of% (@Moves.finish)) ∧
    (type_of% (@CountsFork.fork)) ∧
    (type_of% (@Lengths.series)) ∧
    (type_of% (@Lengths.run)) ∧
    (type_of% (@Exceptional6.certificate)) ∧
    (type_of% (@Exceptional7.certificate)) ∧
    (type_of% (@Exceptional8.certificate)) :=
  ⟨@CountsChain.chain,
    @Moves.roots,
    @Moves.exchange,
    @Moves.double,
    @Moves.legal,
    @Moves.tally,
    @Moves.start,
    @Moves.length,
    @Moves.finish,
    @CountsFork.fork,
    @Lengths.series,
    @Lengths.run,
    @Exceptional6.certificate,
    @Exceptional7.certificate,
    @Exceptional8.certificate⟩

/-- asked#lists-never -/
theorem never :
    (type_of% (@Scale.balanced)) ∧
    (type_of% (@Scale.contains)) :=
  ⟨@Scale.balanced,
    @Scale.contains⟩

/-- asked#lists-pictures -/
theorem pictures :
    (type_of% (@PicturesBound.scalars)) ∧
    (type_of% (@PicturesBound.lowerBound)) ∧
    (type_of% (@PicturesLines.scalar)) ∧
    (type_of% (@PicturesLines.three)) ∧
    (type_of% (@PicturesLines.normalized)) ∧
    (type_of% (@PicturesLines.four)) ∧
    (type_of% (@PicturesLines.allowed)) ∧
    (type_of% (@PicturesLines.uniqueSlope)) ∧
    (type_of% (@PicturesLabels.counts)) ∧
    (type_of% (@PicturesLabels.rename)) ∧
    (type_of% (@PicturesLabels.relabel)) ∧
    (type_of% (@PicturesCounts.bases)) ∧
    (type_of% (@PicturesCounts.cover)) ∧
    (type_of% (@PicturesCounts.bijection)) ∧
    (type_of% (@PicturesCounts.countThree)) ∧
    (type_of% (@PicturesCounts.countFour)) ∧
    (type_of% (@PicturesMaps.squares)) ∧
    (type_of% (@PicturesMaps.bijective)) ∧
    (type_of% (@PicturesMaps.counts)) :=
  ⟨@PicturesBound.scalars,
    @PicturesBound.lowerBound,
    @PicturesLines.scalar,
    @PicturesLines.three,
    @PicturesLines.normalized,
    @PicturesLines.four,
    @PicturesLines.allowed,
    @PicturesLines.uniqueSlope,
    @PicturesLabels.counts,
    @PicturesLabels.rename,
    @PicturesLabels.relabel,
    @PicturesCounts.bases,
    @PicturesCounts.cover,
    @PicturesCounts.bijection,
    @PicturesCounts.countThree,
    @PicturesCounts.countFour,
    @PicturesMaps.squares,
    @PicturesMaps.bijective,
    @PicturesMaps.counts⟩

/-- asked#lists-poles -/
theorem poles :
    (type_of% (@Poles.certificate)) :=
  @Poles.certificate

end Arche.Lessons.Astra.LevelsAboveTreatises.ListsRows
