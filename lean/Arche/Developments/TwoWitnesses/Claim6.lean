import Arche.Drills.Items.TwoWitnesses

set_option autoImplicit false

namespace Arche.Developments.TwoWitnesses.Claim6

/-!
Certificate for the claim `m6` of `dev.ring.factoring.degree-patterns.two-witnesses`, stated in the
exercise "Two primes, from memory".
-/

open Polynomial
open Arche.Drills.Items.TwoWitnesses

/-- The claim `m6`, also in the words of the exercise: `f` is not a product of two polynomials of
positive degree with rational coefficients. -/
theorem certificate (f : ℤ[X]) (hf : f.Monic) (h4 : f.natDegree = 4)
    (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hfp : ∃ a b : (ZMod p)[X], Irreducible a ∧ Irreducible b ∧ a.natDegree = 1 ∧
      b.natDegree = 3 ∧ f.map (Int.castRingHom (ZMod p)) = a * b)
    (hfq : ∃ a b : (ZMod q)[X], Irreducible a ∧ Irreducible b ∧ a.natDegree = 2 ∧
      b.natDegree = 2 ∧ f.map (Int.castRingHom (ZMod q)) = a * b) :
    Irreducible (f.map (algebraMap ℤ ℚ)) ∧
      ¬ ∃ g h : ℚ[X], 0 < g.natDegree ∧ 0 < h.natDegree ∧ f.map (algebraMap ℤ ℚ) = g * h := by
  obtain ⟨a, b, ha, hb, da, db, e⟩ := hfp
  obtain ⟨a', b', ha', hb', da', db', e'⟩ := hfq
  have h := irreducible_of_two hp hq hf (pattern_two ha hb da db e) (pattern_two ha' hb' da' db' e')
    (by omega) (by rw [h4]; decide)
  exact ⟨h, ((irreducible_iff _).1 h).2⟩

end Arche.Developments.TwoWitnesses.Claim6
