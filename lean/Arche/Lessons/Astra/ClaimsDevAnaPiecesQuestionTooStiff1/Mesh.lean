import Arche.Lessons.Astra.ClaimsDevAnaPiecesQuestionTooStiff1.Assembly
namespace Arche.Lessons.Astra.ClaimsDevAnaPiecesQuestionTooStiff1.Mesh
open Set
noncomputable section
open MeasureTheory Nodes
open Arche.Lessons.Astra.AnaPiecesComputation1.Shared
  Arche.Lessons.Astra.AnaPiecesComputation1.Geometry
  Arche.Lessons.Astra.AnaPiecesComputation1.Energy
  Arche.Lessons.GeoPlane.Shared
open scoped RealInnerProductSpace

open Elements
/-- For the given geometric mesh the nodal solution yields an actual
Galerkin function. Every Galerkin function has the computed integral
and its gradient error squared is exactly the loss of volume. -/
theorem row {m : ℕ} (B : Paper m) (hm : 0 < m) {u : P → ℝ} {g : P → P}
    (hu : Rep square u g) (he : Weak square (fun _ => 1) g)
    (hex : ∃ v, Grid.Solves m v) {r : ℝ}
    (hr : ∀ {v}, Grid.Solves m v → Grid.vol m v = r) :
    (∃ v, Gal B.mesh (fun _ => 1) v) ∧
    ∀ v, Gal B.mesh (fun _ => 1) v →
      (∫ z in square, v z) = r ∧
      (∫ z in square, ‖g z - gradient v z‖^2) = (∫ z in square, u z) - r := by
  obtain ⟨existsV,eq⟩ := Assembly.computed B hm hex hr
  exact ⟨existsV,fun v hv => ⟨eq v hv,(Identity.error B.mesh hu he hv).trans
    (by rw [eq v hv])⟩⟩

end
end Arche.Lessons.Astra.ClaimsDevAnaPiecesQuestionTooStiff1.Mesh
