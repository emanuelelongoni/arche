import Mathlib

open Polynomial Finset
namespace Arche.Lessons.Modular.WilsonDifferences

noncomputable def delta (f : ℤ[X]) := taylor 1 f - f

-- In degree d the coefficient of the translate only involves the
-- original coefficients at d and d+1, by the binomial expansion.
private lemma dropDegree (f : ℤ[X]) (d : ℕ) (h : f.natDegree = d+1) :
    (delta f).natDegree = d ∧ (delta f).leadingCoeff = f.leadingCoeff * (d+1 : ℤ) := by
  have hf : f ≠ 0 := by intro e; simp [e] at h
  have top : (taylor 1 f).degree = f.degree := by
    have ht : taylor 1 f ≠ 0 := by
      intro e
      have := natDegree_taylor f 1
      rw [e, natDegree_zero, h] at this
      omega
    rw [degree_eq_natDegree ht, degree_eq_natDegree hf, natDegree_taylor]
  have cancelTop := degree_sub_lt_left top.symm hf (leadingCoeff_taylor 1 f).symm
  have next : (delta f).coeff d = f.leadingCoeff * (d+1 : ℤ) := by
    have bound : (hasseDeriv d f).natDegree < 2 := by
      have := natDegree_hasseDeriv_le f d
      omega
    rw [delta, coeff_sub, taylor_coeff, eval_eq_sum_range' bound, sum_range_succ,
        sum_range_one, hasseDeriv_coeff, hasseDeriv_coeff, leadingCoeff, h]
    simp [add_comm 1 d, Nat.choose_succ_self_right]
    ring
  have nz : (delta f).coeff d ≠ 0 := by
    rw [next]
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr hf) (by positivity)
  have low : (delta f).natDegree ≤ d := by
    have hd : delta f ≠ 0 := by intro e; simp [e] at nz
    apply Nat.le_of_lt_succ
    apply (natDegree_lt_iff_degree_lt hd).mpr
    rw [degree_eq_natDegree hf, h] at cancelTop
    simpa only [delta, ← neg_sub f (taylor 1 f), degree_neg] using cancelTop
  have eq := natDegree_eq_of_le_of_coeff_ne_zero low nz
  exact ⟨eq, by rw [leadingCoeff, eq, next]⟩

private lemma iterateDegree (m : ℕ) (f : ℤ[X]) (h : f.natDegree = m) (x : ℤ) :
    (fwdDiff 1)^[m] (fun y : ℤ => eval y f) x = f.leadingCoeff * m.factorial := by
  induction m generalizing f with
  | zero =>
    have e := eq_C_of_natDegree_le_zero (show f.natDegree ≤ 0 by omega)
    simp only [Function.iterate_zero_apply, leadingCoeff, h]
    conv_lhs => rw [e, eval_C]
    simp
  | succ d ih =>
    obtain ⟨deg, lc⟩ := dropDegree f d h
    have step : fwdDiff 1 (fun y : ℤ => eval y f) = fun y => eval y (delta f) := by
      funext y
      rw [delta, eval_sub, taylor_eval]
      rfl
    rw [Function.iterate_succ_apply, step, ih _ deg, lc, Nat.factorial_succ]
    push_cast
    ring

private lemma powerDiff (m : ℕ) (x : ℤ) :
    (fwdDiff 1)^[m] (fun y : ℤ => y^m) x = m.factorial := by
  simpa using iterateDegree m (X^m) (natDegree_X_pow m) x

private lemma shift (m : ℕ) (f : ℤ → ℤ) :
    (fwdDiff 1)^[m] f 0 =
      ∑ k ∈ range (m+1), (-1 : ℤ)^(m-k) * m.choose k * f k := by
  simpa [zsmul_eq_mul] using fwdDiff_iter_eq_sum_shift (1 : ℤ) f m 0

/-- grp.foundations.wilson-theorem.proof-repeated-differences, steps 1–2 including m=0. -/
theorem factorialSum (m : ℕ) :
    (m.factorial : ℤ) = ∑ k ∈ range (m+1), (-1 : ℤ)^(m-k) * m.choose k * (k : ℤ)^m :=
  (powerDiff m 0).symm.trans (shift m (fun y => y^m))

/-- grp.foundations.wilson-theorem.proof-repeated-differences -/
theorem wilson (p : ℕ) [hp : Fact p.Prime] : (Nat.factorial (p-1) : ZMod p) = -1 := by
  let m := p-1
  have h2 := hp.out.two_le
  have hm : m ≠ 0 := by unfold m; omega
  let b := fun k => (-1 : ZMod p)^(m-k) * m.choose k
  have fac : (m.factorial : ZMod p) =
      ∑ k ∈ range (m+1), b k * (k : ZMod p)^m := by
    simpa [b] using congrArg (Int.castRingHom (ZMod p)) (factorialSum m)
  have full : ∑ k ∈ range (m+1), b k = 0 := by
    simpa [b, hm] using (add_pow (1 : ZMod p) (-1) m).symm
  have mem : 0 ∈ range (m+1) := by simp
  rw [← add_sum_erase _ _ mem] at fac full
  have omittedZero : (m.factorial : ZMod p) = -(-1 : ZMod p)^m := by
    have rest : ∑ k ∈ (range (m+1)).erase 0, b k * (k : ZMod p)^m =
        ∑ k ∈ (range (m+1)).erase 0, b k := by
      apply sum_congr rfl
      intro k hk
      obtain ⟨hne, hk⟩ := mem_erase.mp hk
      have lt := mem_range.mp hk
      have nz : (k : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        exact Nat.not_dvd_of_pos_of_lt (by omega) (by unfold m at lt; omega)
      rw [show (k : ZMod p)^m = 1 from ZMod.pow_card_sub_one_eq_one nz, mul_one]
    rw [rest, Nat.cast_zero, zero_pow hm, mul_zero, zero_add] at fac
    rw [fac]
    simpa [b] using eq_neg_of_add_eq_zero_right full
  have sign : (-1 : ZMod p)^m = 1 := by
    by_cases h : p = 2
    · subst p
      unfold m
      decide +revert
    exact (hp.out.even_sub_one h).neg_one_pow
  exact omittedZero.trans (congrArg Neg.neg sign)

end Arche.Lessons.Modular.WilsonDifferences
