import Mathlib

/-! Certificate of `x.grp.solvable.commutators.02.solution`. Written in River Pilot, set up with DeepSeek V4.1 Flash (the run does not record its model); read against the text by two Opus 5.6 sessions. -/

namespace Arche.Lessons.EasyPieces.CommutatorSquares

universe u

open scoped commutatorElement

theorem main {G : Type u} [Group G] (x y : G)
    (hx : Commute (x * y * x⁻¹ * y⁻¹) x)
    (hy : Commute (x * y * x⁻¹ * y⁻¹) y) :
    (x * y * x⁻¹ * y⁻¹) ^ 2 = x * y ^ 2 * x⁻¹ * (y ^ 2)⁻¹ ∧
    (x * y * x⁻¹ * y⁻¹) ^ 2 = x ^ 2 * y * (x ^ 2)⁻¹ * y⁻¹ := by
  constructor
  · have h := Commute.commutatorElement_pow_right (a := x) (b := y) hy.symm 2
    simpa only [commutatorElement_def] using h
  · have h := Commute.commutatorElement_pow_left (a := x) (b := y) hx.symm 2
    simpa only [commutatorElement_def] using h

end Arche.Lessons.EasyPieces.CommutatorSquares
