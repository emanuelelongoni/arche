import Mathlib
import Arche.Lessons.SobolevSpaces.Weak

namespace Arche.Lessons.Astra.AnaPiecesComputation1.Shared
open MeasureTheory Set Arche.Lessons.SobolevSpaces.Basic
open scoped ContDiff RealInnerProductSpace
noncomputable section

abbrev P := EuclideanSpace ℝ (Fin 2)
def tri (p q r : P) := convexHull ℝ ({p,q,r} : Set P)
def mass (T : Set P) (H : Fin 2 → P → P) := ∑ i, ∫ x in T, ‖H i x‖ ^ 2
def row (u : P → ℝ) (i : Fin 2) := gradient (fun y => gradient u y i)
def side (T : Set P) (g : P → P) (u : P → ℝ) (p q : P) :=
  ∫ x in T, (inner ℝ (g x) (q-p) - (u q - u p)) ^ 2

def SmoothBound : Prop :=
  ∀ (p q r : P) (h : ℝ), (interior (tri p q r)).Nonempty →
    ‖q-p‖ ≤ h → ‖r-p‖ ≤ h → ∀ u : P → ℝ, ContDiff ℝ ∞ u →
    side (tri p q r) (gradient u) u p q ≤ 40 * h^2 * ‖q-p‖^2 * mass (tri p q r) (row u)

end
end Arche.Lessons.Astra.AnaPiecesComputation1.Shared
