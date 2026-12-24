import Arche.Lessons.GeoPlane.PoincarePlane
import Arche.Lessons.GeoPlane.PoincareSphere
import Arche.Lessons.GeoPlane.PoincareHyperbolic

/-! Poincaré's theorem for triangles in the three geometries. -/

noncomputable section
namespace Arche.Lessons.GeoPlane.Poincare
open Set Metric Real Reflect UpperHalfPlane
open Arche.Lessons.Hyperbolic
open Triangles.Corner

/-- geo.tilings.poincare.proof. The corners of the triangle are `A 0`, `A 1`, `A 2`, the angle at
`A k` is `π / N k`, and the side `i` lies opposite to `A i`, so the sides `i ≠ j` form the angle
`π / cox N hN i j`. In each geometry `Tiles` lists the claims (a), (b) and (c). -/
theorem poincare (N : Fin 3 → ℕ) (hN : ∀ k, 2 ≤ N k) :
    -- the sphere
    (∀ A : Fin 3 → SphereTriangle.E3, (∀ i, ‖A i‖ = 1) → LinearIndependent ℝ A →
      (∀ k, SphereTriangle.angle (A k) (A (k+1)) (A (k+2)) = π / N k) →
      Tiles (PoincareSphere.tri A) (fun i => PoincareSphere.onS (PoincareSphere.mir A i))
        (fun i => {x | (x : SphereTriangle.E3) ∈ Submodule.span ℝ {A (i+1), A (i+2)}}) (cox N hN)) ∧
    -- the Euclidean plane
    (∀ A : Fin 3 → EuclideanSpace ℝ (Fin 2), AffineIndependent ℝ A →
      (∀ k, EuclideanGeometry.angle (A (k+1)) (A k) (A (k+2)) = π / N k) →
      Tiles (convexHull ℝ (range A))
        (fun i => (EuclideanGeometry.reflection (affineSpan ℝ {A (i+1), A (i+2)})).toIsometryEquiv)
        (fun i => affineSpan ℝ {A (i+1), A (i+2)}) (cox N hN)) ∧
    -- the hyperbolic plane
    (∀ A : Fin 3 → ℍ, AnglesTangent.Noncollinear (A 0) (A 1) (A 2) →
      (∀ k, Laws.angle (A (k+1)) (A (k+2)) (A k) = π / N k) →
      ∀ (s : Fin 3 → ℍ ≃ᵢ ℍ) (m : Fin 3 → Set ℍ), (∀ i, Form.IsMirror (s i) (m i)) →
      (∀ i, A (i+1) ∈ m i) → (∀ i, A (i+2) ∈ m i) →
      Tiles (Triangles.tri (pt (A 0)) (pt (A 1)) (pt (A 2))) s m (cox N hN)) :=
  ⟨fun _ h1 ind ang => PoincareSphere.poincare ⟨h1, ind⟩ N hN ang,
    fun _ ind ang => PoincarePlane.poincare ind N hN ang,
    fun _ T ang s m hs h1 h2 => PoincareHyperbolic.poincare T N hN ang s m hs h1 h2⟩

end Arche.Lessons.GeoPlane.Poincare
