import Arche.Lessons.Astra.AnaPiecesComputation1.Local
import Arche.Lessons.Astra.AnaPiecesComputation1.Energy

namespace Arche.Lessons.Astra.AnaPiecesComputation1.Mesh
open MeasureTheory Set Filter Arche.Lessons.Astra.AnaPiecesComputation1.Shared
open scoped RealInnerProductSpace Topology ContDiff NNReal
noncomputable section

open Arche.Lessons.Astra.AnaPiecesComputation1.Geometry Arche.Lessons.Astra.AnaPiecesComputation1.Energy
  Arche.Lessons.Astra.AnaPiecesComputation1.Local Arche.Lessons.GeoPlane.Shared

variable {h σ : ℝ} {Ω : Set P} {ι : Type} [Fintype ι]

lemma root {a b c : ℝ} (hb : 0 ≤ b) (hle : a ≤ b^2*c) :
    Real.sqrt a ≤ b * Real.sqrt c := by
  simpa [Real.sqrt_mul (sq_nonneg b),Real.sqrt_sq hb] using Real.sqrt_le_sqrt hle

/-- The continuous solution and its first and second weak derivatives on Ω. -/
structure Solution (Ω : Set P) (f u : P → ℝ) (g : P → P) (H : Fin 2 → P → P)
    : Prop extends Regular Ω u g H where
  rep : Rep Ω u g
  eqn : Weak Ω f g

theorem certificate (M : Mesh ι Ω h σ) (hh : 0 < h) {f u v : P → ℝ}
    {g : P → P} {H : Fin 2 → P → P} (_hf : MemLp f 2 (volume.restrict Ω))
    (hu : Solution Ω f u g H) (hv : Gal M f v) :
    Real.sqrt (∫ x in Ω, ‖g x - gradient v x‖^2) ≤ (13*h/σ) * Real.sqrt (mass Ω H) := by
  obtain ⟨w,hw,hb⟩ := approximation M hu.toRegular
  have hs := M.pos
  exact root (by positivity) ((best M hu.rep hu.eqn hv hw).trans hb)

end
end Arche.Lessons.Astra.AnaPiecesComputation1.Mesh
