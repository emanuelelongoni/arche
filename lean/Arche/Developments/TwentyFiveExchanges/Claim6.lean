import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.MvPolynomial.Rename

set_option autoImplicit false

namespace Arche.Developments.TwentyFiveExchanges.Claim6

/-!
Certificate for the claim `m6` of `dev.grp.permutations.sign.twenty-five-exchanges`, stated in the
section "Another thing to watch".

The variables `x_1, ..., x_n` are written `X 0, ..., X (n - 1)`.
-/

open MvPolynomial

/-- The product of all differences `x_j - x_i` with `i < j`. -/
noncomputable def differences (n : ℕ) : MvPolynomial (Fin n) ℤ :=
  ∏ j, ∏ i ∈ Finset.Iio j, (X j - X i)

/-- The claim `m6`: replacing every variable `x_i` by `x_(s i)` multiplies the product of the
differences by the sign of `s`. The map that replaces the variables is the ring homomorphism
`rename s`; the first part says that it does so. -/
theorem certificate (n : ℕ) (s : Equiv.Perm (Fin n)) :
    (∀ i, rename s (X i : MvPolynomial (Fin n) ℤ) = X (s i)) ∧
    rename s (differences n) = ((Equiv.Perm.sign s : ℤˣ) : ℤ) • differences n := by
  refine ⟨fun i => rename_X _ _, ?_⟩
  have h := s.prod_Iio_comp_eq_sign_mul_prod
    (f := fun i j => (X j - X i : MvPolynomial (Fin n) ℤ)) (fun i j => (neg_sub _ _).symm)
  simp only [differences, map_prod, map_sub, rename_X, zsmul_eq_mul]
  exact h

end Arche.Developments.TwentyFiveExchanges.Claim6
