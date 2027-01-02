import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Data.ZMod.Basic

namespace Arche.Lessons.Astra.ClaimsDevGrpActionsLucasCongruenceRingsOfBeads1.Beads

open Polynomial

/-- The coefficient comparison also works for b > a, when both entries vanish. -/
theorem certificate (p a b : ℕ) (hp : p.Prime) :
    (1 + X : (ZMod p)[X]) ^ (p*a) = (1 + X^p)^a ∧
    ((1 + X : (ZMod p)[X]) ^ (p*a)).coeff (p*b) = ((p*a).choose (p*b) : ZMod p) ∧
    ((1 + X^p : (ZMod p)[X]) ^ a).coeff (p*b) = (a.choose b : ZMod p) ∧
    (p*a).choose (p*b) ≡ a.choose b [MOD p] := by
  let : Fact p.Prime := ⟨hp⟩
  have frob : (1 + X : (ZMod p)[X]) ^ (p*a) = (1 + X^p)^a := by
    rw [pow_mul, add_pow_char, one_pow]
  have lhs := coeff_one_add_X_pow (ZMod p) (p*a) (p*b)
  have rhs := coeff_expand_mul' hp.pos ((1 + X : (ZMod p)[X]) ^ a) b
  rw [map_pow, map_add, map_one, expand_X, coeff_one_add_X_pow] at rhs
  refine ⟨frob, lhs, rhs, (ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
  rw [← lhs, frob, rhs]

end Arche.Lessons.Astra.ClaimsDevGrpActionsLucasCongruenceRingsOfBeads1.Beads
