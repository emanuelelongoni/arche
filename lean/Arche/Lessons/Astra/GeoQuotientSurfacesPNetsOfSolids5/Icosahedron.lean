import Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids5.Forms
import Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids5.Lines

namespace Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids5.Icosahedron

open MvPolynomial Arche.Lessons.Invariants.KleinGroup
open Arche.Lessons.Invariants.KleinCovariants Arche.Lessons.Invariants.Klein
open Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids5.Lines

theorem certificate :
    (Nat.card G = 120 ∧ Exceptional T 30 ∧ Exceptional H 20 ∧ Exceptional f 12 ∧
      ∃ a b c : ℂ, a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧
        (C a * T)^2 + (C b * H)^3 + (C c * f)^5 = 0) ∧
    Table ∧
    (∀ {χ : Type*} [Fintype χ] (dim : χ → ℕ) (e : Fin 9 ≃ χ),
      (∀ k, dim (e k) = extended k) →
      Fintype.card χ = 9 ∧ (∀ k, dim (e k) = ![1,2,3,4,5,6,4,2,3] k) ∧
      ∑ x, dim x ^ 2 = 120) :=
  ⟨Forms.forms, table, fun dim e h => characters dim e h⟩

end Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids5.Icosahedron
