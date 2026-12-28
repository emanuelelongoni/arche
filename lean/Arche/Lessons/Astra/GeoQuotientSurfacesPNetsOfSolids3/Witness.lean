import Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids3.Surface
import Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids3.Proper
import Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids3.Off
import Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids3.Forms
import Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids3.Scalars

namespace Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids3.Witness

/-- All the resolution conditions in the two slope charts, the scalar group
and homogeneous form calculations, and the explicit cubic counterexample. -/
theorem certificate :
    Scalars.Result ∧ Off.Result ∧
    (∀ k : ℕ, 2 ≤ k → (Surface.Smooth k ∧ Surface.Local k) ∧
      ∀ K : Set Atlas.Four, IsCompact K → IsCompact (Atlas.X k ∩ Prod.fst ⁻¹' K)) ∧
    Forms.Result ∧
    Scalars.Invariant (Forms.form 3 1) 3 ∧
    (∀ p : Atlas.Plane, (Atlas.chart 3 false p).1.1.1 = Forms.chart 1 1 p) ∧
    (∀ p : Atlas.Plane, (Cone.Q 3 p).1.1 = Forms.form 3 1 p.1 p.2) ∧
    Forms.contacts 3 1 ≠ 2 * 1 := by
  refine ⟨Scalars.certificate, Off.certificate,
    fun k hk => ⟨Surface.certificate k hk, Proper.certificate k hk⟩,
    Forms.certificate, ?_, ?_, ?_, Forms.certificate.2.2.2.2.2.2⟩
  · intro z hz x y
    rw [Forms.homogeneous, hz, one_mul]
  · intro p
    simp [Atlas.chart, Atlas.rev, Atlas.cone, Forms.chart]
  · intro p
    exact (Forms.certificate.2.1 p.1 p.2).symm

end Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids3.Witness
