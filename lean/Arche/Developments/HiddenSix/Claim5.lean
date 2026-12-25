import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.HiddenSix.Claim5

/-!
Certificate for the claim `m5` of `dev.ring.content.descend.hidden-six`, stated in the section
"Whole numbers and fractions agree".
-/

open Polynomial

/-- A primitive integer polynomial of positive degree is irreducible among the integer polynomials if
and only if it is irreducible among the rational ones. The polynomial `2X + 4` is not irreducible
among the integer polynomials: it is `2 (X + 2)`, and neither factor is a unit. It is irreducible
among the rational ones. -/
theorem certificate :
    (∀ f : ℤ[X], f.IsPrimitive → 0 < f.natDegree →
      (Irreducible f ↔ Irreducible (f.map (algebraMap ℤ ℚ)))) ∧
    (¬ Irreducible (2 * X + 4 : ℤ[X]) ∧ (2 * X + 4 : ℤ[X]) = 2 * (X + 2) ∧
      ¬ IsUnit (2 : ℤ[X]) ∧ ¬ IsUnit (X + 2 : ℤ[X])) ∧
    (2 * X + 4 : ℤ[X]).map (algebraMap ℤ ℚ) = 2 * X + 4 ∧ Irreducible (2 * X + 4 : ℚ[X]) := by
  have e : (2 * X + 4 : ℤ[X]) = 2 * (X + 2) := by ring
  have h2 : ¬ IsUnit (2 : ℤ[X]) := by
    rw [show (2 : ℤ[X]) = C 2 from rfl, isUnit_C]
    decide
  have h3 : ¬ IsUnit (X + 2 : ℤ[X]) := not_isUnit_X_add_C 2
  refine ⟨fun f hf _ => hf.irreducible_iff_irreducible_map_fraction_map,
    ⟨fun h => (h.isUnit_or_isUnit e).elim h2 h3, e, h2, h3⟩, by simp, ?_⟩
  exact irreducible_of_degree_eq_one (degree_linear (a := (2 : ℚ)) (b := 4) two_ne_zero)

end Arche.Developments.HiddenSix.Claim5
