import Arche.Lessons.Rings.EisensteinElements
import Arche.Lessons.Rings.Characteristic

namespace Arche.EisensteinElements
open Polynomial
noncomputable section

def series (p : ℕ) : ℤ[X] := ∑ i ∈ Finset.range p, X^i

theorem primeIdentity {p : ℕ} (hp : p.Prime) :
    cyclotomic p ℂ = ∑ i ∈ Finset.range p, (X : ℂ[X])^i := by
  have product := prod_cyclotomic_eq_X_pow_sub_one hp.pos ℂ
  rw [hp.divisors,Finset.prod_insert (by simp [hp.ne_one.symm]),Finset.prod_singleton,
    cyclotomic_one] at product
  apply mul_right_cancel₀ (show (X-1 : ℂ[X]) ≠ 0 from by simpa using (monic_X_sub_C (1:ℂ)).ne_zero)
  rw [geom_sum_mul, mul_comm, product]

theorem shiftedCoeff (p i : ℕ) :
    (taylor 1 (series p)).coeff i = (p.choose (i+1) : ℤ) := by
  have prod : series p * (X-1) = X^p-1 := geom_sum_mul X p
  have eq := congrArg (taylor 1) prod
  rw [taylor_mul, map_sub, taylor_X, C_1, taylor_one, C_1, add_sub_cancel_right,
    map_sub,taylor_X_pow,C_1,taylor_one,C_1] at eq
  rw [← coeff_mul_X,eq,coeff_sub,coeff_X_add_one_pow]
  rw [coeff_one, ite_eq_right (by omega),sub_zero]

theorem primeSum {p : ℕ} (hp : p.Prime) :
    (∀ i, (taylor 1 (series p)).coeff i = (p.choose (i+1) : ℤ)) ∧
    Irreducible (taylor 1 (series p)) ∧ Irreducible (series p) ∧
    (taylor 1 (series p)).IsPrimitive ∧ ¬ (p : ℤ)^2 ∣ (taylor 1 (series p)).coeff 0 := by
  have pp := Nat.prime_iff_prime_int.mp hp
  have h := hp.two_le
  have tc : (taylor 1 (series p)).coeff (p-1) = 1 := by
    rw [shiftedCoeff, Nat.sub_add_cancel hp.pos,Nat.choose_self, Nat.cast_one]
  have d : (taylor 1 (series p)).natDegree = p-1 := by
    refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr ?_)
      (le_natDegree_of_ne_zero (by rw [tc]; exact one_ne_zero))
    intro i hi
    rw [shiftedCoeff,Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero]
  have m : (taylor 1 (series p)).Monic := by
    rw [Monic,leadingCoeff,d,tc]
  have once : ¬ (p : ℤ)^2 ∣ (taylor 1 (series p)).coeff 0 := by
    rw [shiftedCoeff,zero_add,Nat.choose_one_right]
    exact noSquare pp
  have irr : Irreducible (taylor 1 (series p)) := by
    refine applyElement pp (by omega) d ?_ ?_ ?_ m.isPrimitive
    · rw [tc]; exact mt isUnit_of_dvd_one pp.not_isUnit
    · intro i hi
      rw [shiftedCoeff]
      exact_mod_cast Arche.RingCharacteristic.middle hp (Nat.zero_lt_succ i) (by omega)
    · exact once
  exact ⟨shiftedCoeff p,irr,
    (MulEquiv.irreducible_iff (taylorEquiv (1:ℤ)).toMulEquiv).mp irr, m.isPrimitive, once⟩

theorem sumExercise {p : ℕ} (hp : p.Prime) :
    taylor 1 (series 3) = 3 + 3*X + X^2 ∧
    (taylor 1 (series p)).IsPrimitive ∧
    (¬ (p : ℤ)^2 ∣ (taylor 1 (series p)).coeff 0) ∧
    Irreducible (taylor 1 (series p)) ∧ Irreducible (series p) := by
  obtain ⟨_, shift, back, prim, once⟩ := primeSum hp
  refine ⟨?_, prim, once, shift, back⟩
  norm_num [series, Finset.sum_range_succ, taylor_X, taylor_X_pow]
  ring

end
end Arche.EisensteinElements
