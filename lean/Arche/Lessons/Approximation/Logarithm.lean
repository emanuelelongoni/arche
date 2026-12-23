import Mathlib

namespace Arche.Lessons.Approximation.Logarithm

open Real

private lemma powers (b m : ℕ) (hb : 1 < b) (hm : 1 ≤ m)
    (r : ℚ) (hr : (r:ℝ) = logb b m) :
    ∃ p q : ℕ, 0 < q ∧ m^q = b^p := by
  have B : (1:ℝ) < b := by exact_mod_cast hb
  have M : (1:ℝ) ≤ m := by exact_mod_cast hm
  have e : logb b m * (r.den:ℝ) = r.num := by
    rw [← hr,mul_comm]; exact_mod_cast r.den_mul_eq_num
  have hn : 0 ≤ r.num := by
    exact_mod_cast (show (0:ℝ) ≤ r.num by
      rw [← e]; exact mul_nonneg (logb_nonneg B M) (by positivity))
  refine ⟨r.num.toNat,r.den,r.den_pos,?_⟩
  apply Nat.cast_injective (R := ℝ)
  push_cast
  have t : logb b m * (r.den:ℝ) = (r.num.toNat:ℝ) := by
    rw [e,← Int.cast_natCast,Int.toNat_of_nonneg hn]
  have u := congrArg (fun y : ℝ => (b:ℝ)^y) t
  rwa [rpow_mul_natCast (by positivity),rpow_logb (by positivity) B.ne'
    (by positivity),rpow_natCast] at u

private lemma factors (s t l : ℕ) :
    (2^s*5^t).factorization l =
      (if 2 = l then s else 0) + (if 5 = l then t else 0) := by
  rw [Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_pow,Nat.factorization_pow,Nat.prime_two.factorization,
    (show Nat.Prime 5 by decide).factorization]
  simp [Finsupp.single_apply, eq_comm]

private lemma decimal (m p q : ℕ) (hm : 1 ≤ m) (hq : 0 < q) (e : m^q = 10^p) :
    ∃ s : ℕ, m = 10^s := by
  rw [show (10:ℕ) = 2*5 by decide,mul_pow] at e
  have support (l : ℕ) (hl : Nat.Prime l) (d : l ∣ m) : l = 2 ∨ l = 5 := by
    have d' := dvd_pow d hq.ne'
    rw [e] at d'
    rcases hl.dvd_mul.mp d' with a|a
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp (hl.dvd_of_dvd_pow a))
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hl (by decide : Nat.Prime 5)).mp
        (hl.dvd_of_dvd_pow a))
  let s := m.factorization 2
  let t := m.factorization 5
  have decomp : m = 2^s*5^t := by
    apply Nat.eq_of_factorization_eq (by omega) (by positivity)
    intro l
    rw [factors]
    by_cases h : 2 = l
    · subst l; simp [s]
    by_cases k : 5 = l
    · subst l; simp [t]
    simp only [ite_eq_right h,ite_eq_right k,add_zero]
    by_cases hl : Nat.Prime l
    · exact Nat.factorization_eq_zero_of_not_dvd fun d =>
        (support l hl d).elim (Ne.symm h) (Ne.symm k)
    exact Nat.factorization_eq_zero_of_not_prime _ hl
  have counts (l : ℕ) : q*m.factorization l =
      (if 2 = l then p else 0) + (if 5 = l then p else 0) := by
    rw [← factors,← e,Nat.factorization_pow]; simp
  have a : q*s = p := by simpa [s] using counts 2
  have b : q*t = p := by simpa [t] using counts 5
  have st := Nat.eq_of_mul_eq_mul_left hq (a.trans b.symm)
  exact ⟨s,by rw [show (10:ℕ) = 2*5 by decide,mul_pow,st]; simpa [st] using decomp⟩

/-- x.nt.approx.logarithm.solution. The exponent zero includes one. -/
theorem logarithm :
    (∀ m : ℕ, 1 ≤ m → ((∃ r : ℚ, (r:ℝ) = logb 10 m) ↔ ∃ s : ℕ, m = 10^s)) ∧
    Irrational (logb 10 2) := by
  have iff' (m : ℕ) (hm : 1 ≤ m) :
      (∃ r : ℚ, (r:ℝ) = logb 10 m) ↔ ∃ s : ℕ, m = 10^s := by
    constructor
    · rintro ⟨r,hr⟩
      obtain ⟨p,q,hq,e⟩ := powers 10 m (by decide) hm r (by simpa using hr)
      exact decimal m p q hm hq e
    rintro ⟨s,rfl⟩
    refine ⟨s,?_⟩
    push_cast
    rw [logb_pow,logb,div_self (log_pos (by norm_num : (1:ℝ) < 10)).ne',mul_one]
  refine ⟨iff',fun h => ?_⟩
  obtain ⟨s,e⟩ := (iff' 2 (by decide)).mp (by simpa using h)
  cases s with
  | zero => norm_num at e
  | succ k => rw [pow_succ] at e; omega

/-- nt.approx.false-power.witness. The two explicit inputs give three. -/
theorem witness : 0 < √2 ∧ Irrational (√2) ∧ Irrational (logb 2 9) ∧
    (√2 : ℝ) ^ logb 2 9 = 3 := by
  refine ⟨by positivity,?_,?_,?_⟩
  · rintro ⟨r,hr⟩
    have e : r.num^2 = 2*(r.den:ℤ)^2 := by
      apply Int.cast_injective (α := ℝ)
      push_cast
      have t : (r.den:ℝ)*r = r.num := by exact_mod_cast r.den_mul_eq_num
      rw [← t,hr,mul_pow,sq_sqrt (by norm_num),mul_comm]
    have evenSq (a b : ℤ) (h : a^2 = 2*b^2) : 2 ∣ a :=
      even_iff_two_dvd.mp (Int.even_pow.mp (even_iff_two_dvd.mpr ⟨_,h⟩)).1
    obtain ⟨k,hk⟩ := evenSq _ _ e
    have d := evenSq (r.den:ℤ) k (by rw [hk] at e; nlinarith)
    have a : 2 ∣ r.num.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr (evenSq _ _ e)
    have b : 2 ∣ r.den := by exact_mod_cast d
    exact Nat.prime_two.not_dvd_one (r.reduced.gcd_eq_one ▸ Nat.dvd_gcd a b)
  · rintro ⟨r,hr⟩
    obtain ⟨p,q,hq,e⟩ := powers 2 9 (by decide) (by decide) r (by simpa using hr)
    have hp : p ≠ 0 := by
      intro h; rw [h,pow_zero] at e
      exact (one_lt_pow₀ (by decide : 1 < (9:ℕ)) hq.ne').ne' e
    have odd : Odd (9^q : ℕ) := (show Odd (9:ℕ) by norm_num).pow
    rw [e] at odd
    exact Nat.not_even_iff_odd.mpr odd (even_iff_two_dvd.mpr (dvd_pow_self _ hp))
  · rw [sqrt_eq_rpow,← rpow_mul (by norm_num),mul_comm,
      rpow_mul (by norm_num),rpow_logb (by norm_num) (by norm_num) (by norm_num),
      ← sqrt_eq_rpow]
    norm_num

end Arche.Lessons.Approximation.Logarithm
