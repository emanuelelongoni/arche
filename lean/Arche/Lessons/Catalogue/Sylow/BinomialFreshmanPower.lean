import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Tactic

/-! # The binomial coefficient `p ^ n * m` over `p ^ n` modulo `p`, by powers of `1 + X` -/

namespace Arche.Lessons.Catalogue.Sylow.BinomialFreshmanPower

open Polynomial

/-- `(1 + y) ^ p = 1 + y ^ p` in characteristic `p`, since `p` divides the inner binomial
coefficients. -/
lemma freshman {p : ℕ} (hp : p.Prime) (y : (ZMod p)[X]) : (1 + y) ^ p = 1 + y ^ p := by
  rw [add_comm, add_pow, Finset.sum_range_succ, Finset.sum_eq_single 0]
  · simp [add_comm]
  · intro i hi h0
    have d : p ∣ p.choose i := hp.dvd_choose_self h0 (Finset.mem_range.mp hi)
    have z : ((p.choose i : ℕ) : (ZMod p)[X]) = 0 := by
      rw [← Polynomial.C_eq_natCast, (ZMod.natCast_eq_zero_iff _ _).mpr d, C_0]
    rw [z, mul_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr hp.pos) h

/-- `(1 + X) ^ (p ^ n) = 1 + X ^ (p ^ n)`, by induction on `n`. -/
lemma power {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (1 + X : (ZMod p)[X]) ^ p ^ n = 1 + X ^ p ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_mul, ih, freshman hp, ← pow_mul]

/-- For a prime `p`, `n ≥ 0` and `m ≥ 1`, the binomial coefficient of `p ^ n * m` over `p ^ n` is
congruent to `m` modulo `p`.
Atom: `grp.sylow.binomial-congruence.proof-freshman-power`. -/
theorem certificate {p : ℕ} (hp : p.Prime) (n : ℕ) {m : ℕ} (_hm : 1 ≤ m) :
    (p ^ n * m).choose (p ^ n) ≡ m [MOD p] := by
  have pos : 0 < p ^ n := pow_pos hp.pos n
  have same : (1 + X : (ZMod p)[X]) ^ (p ^ n * m) =
      ∑ j ∈ Finset.range (m + 1), ((m.choose j : ℕ) : (ZMod p)[X]) * X ^ (p ^ n * j) := by
    rw [pow_mul, power hp, add_comm, add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [one_pow, mul_one, ← pow_mul, mul_comm]
  have c := congrArg (fun f : (ZMod p)[X] => f.coeff (p ^ n)) same
  simp only [coeff_one_add_X_pow, finsetSum_coeff] at c
  rw [Finset.sum_eq_single 1] at c
  · refine (ZMod.natCast_eq_natCast_iff _ _ _).mp ?_
    rw [c, mul_one, ← Polynomial.C_eq_natCast, coeff_C_mul, coeff_X_pow]
    simp
  · intro j _ hj
    rw [← Polynomial.C_eq_natCast, coeff_C_mul, coeff_X_pow, ite_eq_right, mul_zero]
    intro h
    exact hj (Nat.eq_of_mul_eq_mul_left pos (by rw [← h, mul_one]))
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega)) h

end Arche.Lessons.Catalogue.Sylow.BinomialFreshmanPower
