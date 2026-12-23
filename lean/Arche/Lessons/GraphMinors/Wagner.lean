import Arche.Lessons.GraphMinors.Kuratowski

open SimpleGraph
namespace Arche.Lessons.GraphMinors.Wagner
universe u
variable {V : Type u} [Finite V]

/-- Step 1. One of the two graphs is a minor exactly if a subdivision of one of them is present. -/
lemma step1 (G : SimpleGraph V) :
    IsMinor K5 G ∨ IsMinor K33 G ↔ HasSubdiv K5 G ∨ HasSubdiv K33 G := by
  constructor
  · rintro (m | m)
    · exact Lift.lift.{u, 0}.2 m
    · exact Or.inr (Lift.lift.{u, 0}.1 _ K33 Lift.K33_degree m)
  · exact Or.imp HasSubdiv.isMinor HasSubdiv.isMinor

/-- comb.minors.wagner.proof. Step 2: a graph is planar exactly if neither `K5` nor `K33` is a minor
of it. -/
theorem wagner (G : SimpleGraph V) : Planar G ↔ ¬ IsMinor K5 G ∧ ¬ IsMinor K33 G := by
  rw [Kuratowski.kuratowski, ← not_or, ← step1, not_or]

end Arche.Lessons.GraphMinors.Wagner
