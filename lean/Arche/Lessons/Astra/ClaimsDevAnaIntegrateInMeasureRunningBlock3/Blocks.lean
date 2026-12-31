import Arche.Lessons.Astra.ClaimsDevAnaIntegrateInMeasureRunningBlock3.Circle
import Arche.Lessons.Astra.ClaimsDevAnaIntegrateInMeasureRunningBlock3.Mean
import Arche.Lessons.Astra.ClaimsDevAnaIntegrateInMeasureRunningBlock3.Almost
import Arche.Lessons.Astra.ClaimsDevAnaIntegrateInMeasureRunningBlock3.Tail

namespace Arche.Lessons.Astra.ClaimsDevAnaIntegrateInMeasureRunningBlock3.Blocks
open Set Arche.Lessons.Astra.ClaimsDevAnaIntegrateInMeasureRunningBlock3.Shared MeasureTheory Filter Topology

/-- n = 0 represents the first bar, whose base and height use 1^q and 1^p.
On the circle we use the representatives [0,1) and extend the bars by zero. -/
theorem certificate (m : Mode) (p q : ℝ) :
    (Tendsto (fun n => ∫ x, |bar m p q n x|) atTop (𝓝 0) ↔ vanishes m p q) ∧
    (TendstoInMeasure volume (bar m p q) atTop (fun _ => 0) ↔
      p < 0 ∨ Tendsto (width m q) atTop (𝓝 0)) ∧
    ((∀ᵐ x ∂volume, Tendsto (fun n => bar m p q n x) atTop (𝓝 0)) ↔
      p < 0 ∨ escapes q m) ∧
    (tails m p q ↔ p ≤ 0 ∨ vanishes m p q) :=
  ⟨(Mean.mean m p q).1, (Mean.mean m p q).2,
    Almost.almost Circle.circle m p q, Tail.tail m p q⟩

end Arche.Lessons.Astra.ClaimsDevAnaIntegrateInMeasureRunningBlock3.Blocks
