import Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.MiddleCurve
import Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Away
namespace Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Solid
open Arche.Lessons.Linear SU2CoversSO3
open Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Insert
open Poles Canonical Topology Set
attribute [local instance] PoleCountingEquation.poleAction PoleCountingEquation.orbitEnum
noncomputable section

theorem certificate (G : Subgroup Q) [Finite G] (minus : (-1 : Q) ∈ G) :
    IsQuotientMap (π G) ∧
    (∀ p q, π G p = π G q ↔ ∃ g : G, Station.rot g.val ![p.1,p.2] = ![q.1,q.2]) ∧
    ∃ D : Corners (Base G) (Space G) (Orbs G),
      D.n = depth G ∧ D.o = π G 0 ∧ D.q = (orbit G).q ∧
      Resolution.Projection G D ∧ Resolution.Net G D ∧
      MiddleCurve.Line G D ∧ Resolution.Orders G (orbit G) D ∧
      ∃ R : Set D.Regular, T2Space D.X ∧
        (∀ x : D.X, ∃ U u, D.Included R U u ∧ x ∈ range u) ∧
        (∀ U u, D.Included R U u → IsOpen U ∧ IsOpenEmbedding u) ∧
        (∀ U u, D.Included R U u → ∀ V v, D.Included R V v → Change u v) ∧
        (∀ x, D.resolve x ≠ D.o →
          ∃ r ∈ R, ∃ p : r.dom, D.reg r p = x ∧ Away.Local G (D.resolve ∘ D.reg r) p) := by
  obtain ⟨D,hn,ho,hq,frames,free,_,pole,chart,near⟩ :=
    AtPoles.certificate G (orbit G) (fun _ => rfl) minus
  obtain ⟨_,proper,surj,unique⟩ := D.resolution
  refine ⟨quotient G,Canonical.fibres G minus,D,hn,?_,hq,
    ⟨proper,surj,unique,D.zero_fibre⟩,Resolution.net G D minus hn,
    MiddleCurve.certificate G D minus ho hq free near,Resolution.orders G (orbit G) D ho hq chart,
    Away.certificate G D hq ho frames chart free pole⟩
  rw [ho,π,FiniteOrbit.Orbit.o]
  apply congrArg (orbit G).σ
  apply Subtype.ext
  simp [Cyclic.project,Cyclic.invariants]
  rfl
end
end Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Solid
