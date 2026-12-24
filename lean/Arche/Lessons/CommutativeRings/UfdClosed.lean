import Mathlib

namespace Arche.Lessons.CommutativeRings.UfdClosed

open IsFractionRing IsLocalization Polynomial UniqueFactorizationMonoid
variable {A K : Type*} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
  [Field K] [Algebra A K] [IsFractionRing A K]

/-- ring.comm.ufd-closed.proof. Clearing denominators leaves just the leading term
modulo the denominator. -/
theorem certificate {x : K} (h : IsIntegral A x) : IsInteger A x := by
  obtain ⟨p, hp, hx⟩ := h
  rw [← aeval_def] at hx
  have cleared := num_isRoot_scaleRoots_of_aeval_eq_zero hx
  have divides : (den A x : A) ∣ num A x ^ p.natDegree := by
    have lead : (den A x : A) ∣ p.leadingCoeff * num A x ^ p.natDegree := by
      rw [← coeff_scaleRoots_natDegree]
      apply dvd_term_of_isRoot_of_dvd_terms _ cleared
      intro j hj
      by_cases! lt : j < p.natDegree
      · rw [coeff_scaleRoots]
        refine (dvd_mul_of_dvd_right ?_ _).mul_right _
        convert pow_dvd_pow (den A x : A) (Nat.succ_le_iff.mpr (lt_tsub_iff_left.mpr _))
        · exact (pow_one _).symm
        simpa using lt
      rw [← natDegree_scaleRoots p (den A x)] at *
      rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_ne lt hj.symm), zero_mul]
      exact dvd_zero _
    simpa [hp.leadingCoeff] using lead
  have unit : IsUnit (den A x : A) := by
    apply isUnit_of_dvd_one
    apply dvd_of_dvd_mul_left_of_no_prime_factors
      (mem_nonZeroDivisors_iff_ne_zero.mp (den A x).property) _ (show
        (den A x : A) ∣ 1 * num A x ^ p.natDegree by simpa using divides)
    intro q qb qa prime
    exact prime.not_isUnit (num_den_reduced A x (prime.dvd_of_dvd_pow qa) qb)
  exact isInteger_of_isUnit_den unit

/-- ring.comm.ufd-closed.proof, rational specialization. -/
theorem rational {x : ℚ} (h : IsIntegral ℤ x) : ∃ a : ℤ, (a : ℚ) = x :=
  certificate h

end Arche.Lessons.CommutativeRings.UfdClosed
