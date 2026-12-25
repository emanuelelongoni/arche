import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.InsteadOfExponents.Claim5

/-!
Certificate for the claim `m5` of `dev.ring.free.monoid.instead-of-exponents`, stated in the section "Highest terms".
-/

open Polynomial Finset

/-- The die has the leading coefficient `1` and the degree `6`. -/
theorem die : (∑ i ∈ Icc 1 6, X ^ i : ℤ[X]).Monic ∧ (∑ i ∈ Icc 1 6, X ^ i : ℤ[X]).natDegree = 6 := by
  have e : (∑ i ∈ Icc 1 6, X ^ i : ℤ[X]) = X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X := by
    rw [show Icc 1 6 = {1, 2, 3, 4, 5, 6} by decide]
    simp
    ring
  rw [e]
  exact ⟨by monicity!, by compute_degree!⟩

/-- The claim `m5`. -/
theorem certificate :
    (∀ s t : ℤ[X], (∑ i ∈ Icc 1 6, X ^ i) * s = (∑ i ∈ Icc 1 6, X ^ i) * t → s = t) ∧
    ∀ s : ℤ[X], s ≠ 0 → ∀ (n : ℕ) (c : ℤ), s.natDegree = n → s.leadingCoeff = c →
      (∑ i ∈ Icc 1 6, X ^ i) * s ≠ 0 ∧ ((∑ i ∈ Icc 1 6, X ^ i) * s).natDegree = n + 6 ∧
        ((∑ i ∈ Icc 1 6, X ^ i) * s).leadingCoeff = c := by
  obtain ⟨hm, hd⟩ := die
  refine ⟨fun s t h => mul_left_cancel₀ hm.ne_zero h, ?_⟩
  rintro s hs n c rfl rfl
  exact ⟨mul_ne_zero hm.ne_zero hs, by rw [natDegree_mul hm.ne_zero hs, hd, add_comm],
    by rw [leadingCoeff_mul, hm.leadingCoeff, one_mul]⟩

end Arche.Developments.InsteadOfExponents.Claim5
