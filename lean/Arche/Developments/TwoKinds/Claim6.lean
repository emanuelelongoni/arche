import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.TwoKinds.Claim6

/-!
Certificate for the claim `m6` of `dev.ring.content.inheritance.two-kinds`.

The letters `X` and `Y` are `X 0` and `X 1` in `MvPolynomial (Fin 2) K`.
-/

open MvPolynomial

/-- The claim `m6`. -/
theorem certificate (K : Type*) [Field K] :
    Irreducible (X 1 ^ 2 - X 0 ^ 3 : MvPolynomial (Fin 2) K) := by
  -- take `Y` as the variable, and polynomials in `X` as coefficients
  let e := (renameEquiv K (Equiv.swap (0 : Fin 2) 1)).trans (finSuccEquiv K 1)
  have he : e (X 1 ^ 2 - X 0 ^ 3) = Polynomial.X ^ 2 - Polynomial.C (X 0 ^ 3) := by
    have h1 : finSuccEquiv K 1 (X 1) = Polynomial.C (X 0) := finSuccEquiv_X_succ (j := 0)
    simp [e, h1, finSuccEquiv_X_zero]
  refine Irreducible.of_map (f := e) ?_
  rw [he, (Polynomial.monic_X_pow_sub_C _ two_ne_zero).irreducible_iff_roots_eq_zero_of_degree_le_three
    (by rw [Polynomial.natDegree_X_pow_sub_C]) (by rw [Polynomial.natDegree_X_pow_sub_C]; norm_num)]
  refine Multiset.eq_zero_of_forall_notMem fun g hg => ?_
  -- a root `g` has `g² = X³`, and the degrees do not fit
  have h : g ^ 2 = X 0 ^ 3 := by
    have := (Polynomial.mem_roots'.1 hg).2
    simpa [Polynomial.IsRoot, sub_eq_zero] using this
  have h2 := congrArg (fun p => (aeval (fun _ => (Polynomial.X : Polynomial K)) p).natDegree) h
  simp only [map_pow, aeval_X, Polynomial.natDegree_pow, Polynomial.natDegree_X] at h2
  omega

end Arche.Developments.TwoKinds.Claim6
