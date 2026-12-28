import Arche.Lessons.Astra.GeoEight2.ConcretePlus
import Arche.Lessons.Astra.GeoEight2.ConcreteMinus
namespace Arche.Lessons.Astra.GeoEight2.Concrete
open Set
noncomputable section
open Shared hiding phi psi
open Arche.Lessons.Astra.GeoEight1.Level (U V W phi psi)
open scoped Real

theorem certificate :
    Conditions 1 phi ∧ Conditions (-1) psi ∧
    (∀ z ∈ H, T (-1) psi z = 128*((V z + W z)/U z^2 + (W z-U z)/V z^2)) ∧
    ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t →
      ‖PlusError phi t‖ ≤ C * Real.exp (-π*t) ∧
      ‖MinusError psi t‖ ≤ C * Real.exp (-π*t) := by
  have h := ConcreteMinus.data
  exact Solutions.certificate ConcretePlus.data h.du h.dv h.dw h.nz h.rel h.shift h.inv
    ConcreteMinus.series
end
end Arche.Lessons.Astra.GeoEight2.Concrete
