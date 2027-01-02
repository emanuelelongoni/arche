import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevRingCircleSphereOneMinusHeight3.Conic

open MvPolynomial

/-- A polynomial square root of d - y² would divide y by differentiation,
hence would divide the nonzero constant d. -/
private lemma noRoot {K : Type} [Field K] [CharZero K] (d : K) (hd : d ≠ 0)
    (l : MvPolynomial (Fin 1) K) (h : l^2 + (X 0^2 - C d) = 0) : False := by
  have e := congrArg (pderiv 0) h
  simp at e
  have eq : l * pderiv 0 l + X 0 = 0 := by
    apply mul_left_cancel₀ (two_ne_zero (α := MvPolynomial (Fin 1) K))
    linear_combination e
  have dvd : l ∣ C d := by
    refine ⟨l - X 0 * pderiv 0 l, ?_⟩
    linear_combination X 0 * eq - h
  have unit := isUnit_of_dvd_unit dvd ((isUnit_iff_ne_zero.mpr hd).map C)
  obtain ⟨r,_,rfl⟩ := isUnit_iff_eq_C_of_isReduced.mp unit
  simp at eq

lemma conic {K : Type} [Field K] [CharZero K] (d : K) (hd : d ≠ 0) :
    Prime (X 0 ^ 2 + X 1 ^ 2 - C d : MvPolynomial (Fin 2) K) := by
  refine Irreducible.prime ?_
  let E := finSuccEquiv K 1
  rw [← MulEquiv.irreducible_iff E]
  have h1 : E (X 1) = Polynomial.C (X 0) := finSuccEquiv_X_succ (j := 0)
  have hc : E (C d) = Polynomial.C (C d) := E.commutes d
  rw [map_sub, map_add, map_pow, map_pow, h1, hc,
    show E (X 0) = Polynomial.X from finSuccEquiv_X_zero, add_sub_assoc,
    ← map_pow, ← map_sub]
  have deg : (Polynomial.X ^ 2 +
      Polynomial.C (X 0 ^ 2 - C d : MvPolynomial (Fin 1) K)).natDegree = 2 :=
    Polynomial.natDegree_X_pow_add_C
  rw [(Polynomial.monic_X_pow_add_C _ two_ne_zero).irreducible_iff_roots_eq_zero_of_degree_le_three
    (by rw [deg]) (by rw [deg]; norm_num)]
  refine Multiset.eq_zero_of_forall_notMem fun l hl => ?_
  apply noRoot d hd l
  simpa only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C] using (Polynomial.mem_roots'.mp hl).2

end Arche.Lessons.Astra.ClaimsDevRingCircleSphereOneMinusHeight3.Conic
