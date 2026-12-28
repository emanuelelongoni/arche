import Arche.Lessons.Degree.HairyBallDegree
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevTopDegreeDegreeNeedleThroughTheCloth2.Spheres
open Arche.Lessons.Degree.Degree Metric Set Complex
open scoped ContDiff Topology

open Arche.Lessons.Degree.HairyBallDegree

def comb (m : ℕ) := ∃ v, Field m v

theorem certificate : comb 1 ∧ ¬ comb 2 ∧ comb 3 ∧ ¬ comb 4 ∧ comb 7 := by
  have h (m : ℕ) (hm : 1 ≤ m) : comb m ↔ Odd m := hairy_ball m hm
  rw [h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide), h 7 (by decide)]
  simp only [Nat.odd_iff]
  decide
end Arche.Lessons.Astra.ClaimsDevTopDegreeDegreeNeedleThroughTheCloth2.Spheres
