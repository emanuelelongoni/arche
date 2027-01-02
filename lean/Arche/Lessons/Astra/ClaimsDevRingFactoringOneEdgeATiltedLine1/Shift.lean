import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral
import Mathlib.Tactic

namespace Arche.Lessons.Astra.ClaimsDevRingFactoringOneEdgeATiltedLine1.Shift

open Polynomial

private theorem shift_iff {R : Type*} [CommRing R] (f : R[X]) :
    Irreducible (f.comp (X + 1)) ↔ Irreducible f := by
  rw [← C_1, ← taylor_apply]
  exact MulEquiv.irreducible_iff (taylorEquiv (1 : R)).toMulEquiv

theorem m6 :
    (∀ f : ℚ[X], Irreducible (f.comp (X + 1)) ↔ Irreducible f) ∧
    (∀ p : ℕ, p.Prime → Irreducible (∑ i ∈ Finset.range p, (X : ℤ[X]) ^ i)) ∧
    ((1 + X + X ^ 2 + X ^ 3 + X ^ 4 : ℤ[X]).comp (X + 1) =
      X ^ 4 + 5 * X ^ 3 + 10 * X ^ 2 + 10 * X + 5) ∧
    (1 + X + X ^ 2 + X ^ 3 : ℤ[X]) = (1 + X) * (1 + X ^ 2) := by
  refine ⟨shift_iff, ?_, ?_, by ring⟩
  · intro p hp
    let : Fact p.Prime := ⟨hp⟩
    rw [← cyclotomic_prime]
    apply (shift_iff _).mp
    apply (cyclotomic_comp_X_add_one_isEisensteinAt p).irreducible
    · exact (Ideal.span_singleton_prime (mod_cast hp.ne_zero)).mpr
        (Nat.prime_iff_prime_int.mp hp)
    · rw [← C_1]
      exact ((cyclotomic.monic p ℤ).comp (monic_X_add_C 1) (by simp)).isPrimitive
    · rw [natDegree_comp, ← C_1, natDegree_X_add_C, mul_one, natDegree_cyclotomic,
        Nat.totient_prime hp]
      exact Nat.sub_pos_of_lt hp.one_lt
  · simp only [add_comp, one_comp, X_comp, pow_comp]
    ring

end Arche.Lessons.Astra.ClaimsDevRingFactoringOneEdgeATiltedLine1.Shift
