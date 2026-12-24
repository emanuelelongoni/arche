import Arche.Lessons.CircleMaps.Counterexample
namespace Arche.Lessons.CircleMaps.FalseIrrational
open Shared Semiconjugacy Counterexample

/-- top.circle-maps.false-irrational.witness. The negation of the claim: an irrational rotation
number does not give a homeomorphism `φ` of the circle with `φ (f z) = φ z + ρ(F)`. -/
theorem falseIrrational : ¬ ∀ F : Lift, Irrational F.rho →
    ∃ φ : RZ ≃ₜ RZ, ∀ z, φ (F.circle z) = φ z + (F.rho : RZ) := by
  intro claim
  -- Denjoy's map with rotation number `√2` has no dense orbit
  obtain ⟨F,_,r,none,_⟩ := counterexample (√2) irrational_sqrt_two
  have irr : Irrational F.rho := r ▸ irrational_sqrt_two
  obtain ⟨φ,h⟩ := claim F irr
  -- `φ` carries the orbit of `0` to an orbit of the rotation, which is dense
  exact none 0 (pullback irr h 0)
end Arche.Lessons.CircleMaps.FalseIrrational
