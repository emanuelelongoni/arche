import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! Equations with a solution modulo every number and none in integers:
`nt.remainders.false-every-clock.witness`, `nt.remainders.eg-no-sign` and
`x.nt.remainders.two-fractions.solution`. -/

namespace Arche.Lessons.Next.N5Remainders.EveryModulus
open Polynomial

/-- The Chinese remainder theorem for two coprime moduli, in the form used here. -/
private lemma crt {m n : ℤ} (h : IsCoprime m n) (u v : ℤ) :
    ∃ x : ℤ, x ≡ u [ZMOD m] ∧ x ≡ v [ZMOD n] := by
  obtain ⟨r, s, h⟩ := h
  refine ⟨u * (s * n) + v * (r * m), Int.modEq_iff_dvd.mpr ⟨(u - v) * r, ?_⟩,
    Int.modEq_iff_dvd.mpr ⟨(v - u) * s, ?_⟩⟩
  · linear_combination (-u) * h
  · linear_combination (-v) * h

/-- A number that is coprime to the modulus has an inverse. -/
private lemma inverse {a m : ℤ} (h : IsCoprime a m) : ∃ u : ℤ, a * u ≡ 1 [ZMOD m] := by
  obtain ⟨r, s, h⟩ := h
  exact ⟨r, Int.modEq_iff_dvd.mpr ⟨s, by linear_combination (-1 : ℤ) * h⟩⟩

/-- If `x ≡ u` and `a u ≡ 1` modulo `m`, then `m` divides `a x - 1`. -/
private lemma dvd_of {a m x u : ℤ} (hx : x ≡ u [ZMOD m]) (hu : a * u ≡ 1 [ZMOD m]) :
    m ∣ a * x - 1 :=
  ((hx.mul_left a).trans hu).symm.dvd

/-! ### One half and one third -/

/-- `f = (2X - 1)(3X - 1)`. -/
noncomputable def f : ℤ[X] := (2 * X - 1) * (3 * X - 1)

lemma eval_f (x : ℤ) : f.eval x = (2 * x - 1) * (3 * x - 1) := by simp [f]

/-- `nt.remainders.false-every-clock.witness`. -/
theorem every_clock :
    f = 6 * X ^ 2 - 5 * X + 1 ∧
    (∀ x : ℚ, aeval x f = 0 ↔ x = 1 / 2 ∨ x = 1 / 3) ∧
    (¬ ∃ x : ℤ, f.eval x = 0) ∧
    (∀ m : ℕ, 1 ≤ m → ∃ x : ℤ, f.eval x ≡ 0 [ZMOD m]) ∧
    -- the numbers for `m = 100`
    ((100 : ℤ) = 2 ^ 2 * 25 ∧ (2 * 13 : ℤ) ≡ 1 [ZMOD 25] ∧ (3 * 3 : ℤ) ≡ 1 [ZMOD 4] ∧
      (63 : ℤ) ≡ 13 [ZMOD 25] ∧ (63 : ℤ) ≡ 3 [ZMOD 4] ∧ f.eval 63 = 125 * 188 ∧
      f.eval 63 = 23500 ∧ f.eval 63 ≡ 0 [ZMOD 100]) ∧
    -- where the claim goes wrong: `x` can stand for `1/2`, or must stand for `1/3`
    (∀ m : ℕ, Odd m → ∃ x : ℤ, 2 * x ≡ 1 [ZMOD m] ∧ f.eval x ≡ 0 [ZMOD m]) ∧
    (∀ (e : ℕ) (x : ℤ), f.eval x ≡ 0 [ZMOD 2 ^ e] → 3 * x ≡ 1 [ZMOD 2 ^ e]) ∧
    -- the claim is refuted
    ¬ ∀ h : ℤ[X], (∀ m : ℕ, 1 ≤ m → ∃ x : ℤ, h.eval x ≡ 0 [ZMOD m]) → ∃ x : ℤ, h.eval x = 0 := by
  have none : ¬ ∃ x : ℤ, f.eval x = 0 := by
    rintro ⟨x, hx⟩
    rw [eval_f] at hx
    rcases mul_eq_zero.mp hx with h | h <;> omega
  have roots : ∀ m : ℕ, 1 ≤ m → ∃ x : ℤ, f.eval x ≡ 0 [ZMOD m] := by
    intro m hm
    obtain ⟨e, k, hk, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (n := m) (by omega)
    have c2 : IsCoprime (2 : ℤ) k :=
      Nat.isCoprime_iff_coprime.mpr (Nat.coprime_two_left.mpr hk)
    have c3 : IsCoprime (3 : ℤ) (2 ^ e) :=
      IsCoprime.pow_right ⟨1, -1, by norm_num⟩
    obtain ⟨u, hu⟩ := inverse c2
    obtain ⟨v, hv⟩ := inverse c3
    obtain ⟨x, xu, xv⟩ := crt (c2.symm.pow_right (n := e)) u v
    refine ⟨x, Int.modEq_zero_iff_dvd.mpr ?_⟩
    rw [eval_f]
    push_cast
    rw [mul_comm ((2 : ℤ) ^ e)]
    exact mul_dvd_mul (dvd_of xu hu) (dvd_of xv hv)
  refine ⟨?_, fun x => ?_, none, roots, ?_, fun m hm => ?_, fun e x hx => ?_,
    fun h => none (h f roots)⟩
  · rw [f]; ring
  · have e : aeval x f = (2 * x - 1) * (3 * x - 1) := by
      have h2 : aeval x (2 : ℤ[X]) = 2 := map_ofNat _ 2
      have h3 : aeval x (3 : ℤ[X]) = 3 := map_ofNat _ 3
      simp [f, h2, h3]
    rw [e, mul_eq_zero]
    constructor
    · rintro (h | h)
      · left; linarith
      · right; linarith
    · rintro (h | h)
      · left; rw [h]; norm_num
      · right; rw [h]; norm_num
  · simp only [eval_f]
    decide
  · obtain ⟨x, hx⟩ := inverse (a := 2) (m := m)
      (Nat.isCoprime_iff_coprime.mpr (Nat.coprime_two_left.mpr hm))
    refine ⟨x, hx, Int.modEq_zero_iff_dvd.mpr ?_⟩
    rw [eval_f]
    exact hx.symm.dvd.mul_right _
  · have d := Int.modEq_zero_iff_dvd.mp hx
    rw [eval_f] at d
    have co : IsCoprime ((2 : ℤ) ^ e) (2 * x - 1) := IsCoprime.pow_left ⟨x, -1, by ring⟩
    exact (Int.modEq_iff_dvd.mpr (co.dvd_of_dvd_mul_left d)).symm

/-! ### Remainders do not see the sign -/

/-- `nt.remainders.eg-no-sign`. -/
theorem no_sign :
    (¬ ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = -1) ∧
    (¬ ∃ x y z w : ℝ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = -1) ∧
    (∀ m : ℕ, 1 ≤ m → ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = m - 1 ∧
      x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ≡ -1 [ZMOD m]) ∧
    ∀ m : ℕ, 1 ≤ m → ∀ r : ℤ, ∃ a b : ℤ, 0 < a ∧ b < 0 ∧ a ≡ r [ZMOD m] ∧ b ≡ r [ZMOD m] := by
  refine ⟨?_, ?_, fun m hm => ?_, fun m hm r => ?_⟩
  · rintro ⟨x, y, z, w, h⟩
    linarith [sq_nonneg x, sq_nonneg y, sq_nonneg z, sq_nonneg w]
  · rintro ⟨x, y, z, w, h⟩
    linarith [sq_nonneg x, sq_nonneg y, sq_nonneg z, sq_nonneg w]
  · obtain ⟨x, y, z, w, h⟩ := Nat.sum_four_squares (m - 1)
    have e : (x : ℤ) ^ 2 + (y : ℤ) ^ 2 + (z : ℤ) ^ 2 + (w : ℤ) ^ 2 = m - 1 := by
      have h := congrArg (Nat.cast : ℕ → ℤ) h
      push_cast [Nat.cast_sub hm] at h
      exact h
    exact ⟨x, y, z, w, e, by rw [e]; exact Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩⟩
  · have m1 : (1 : ℤ) ≤ m := by exact_mod_cast hm
    refine ⟨r + m * (|r| + 1), r - m * (|r| + 1), ?_, ?_, ?_, ?_⟩
    · nlinarith [neg_abs_le r, abs_nonneg r]
    · nlinarith [le_abs_self r, abs_nonneg r]
    · exact Int.modEq_iff_dvd.mpr ⟨-(|r| + 1), by ring⟩
    · exact Int.modEq_iff_dvd.mpr ⟨|r| + 1, by ring⟩

/-! ### Two fractions -/

/-- Step 1. Modulo a common prime divisor of `a` and `b` every value is `1`. -/
lemma no_root {a b : ℤ} {l : ℕ} (hl : l.Prime) (ha : (l : ℤ) ∣ a) (hb : (l : ℤ) ∣ b) (x : ℤ) :
    (a * x - 1) * (b * x - 1) ≡ 1 [ZMOD l] ∧ ¬ (a * x - 1) * (b * x - 1) ≡ 0 [ZMOD l] := by
  have one : (a * x - 1) * (b * x - 1) ≡ 1 [ZMOD l] := by
    have h1 : a * x - 1 ≡ -1 [ZMOD l] :=
      (Int.modEq_iff_dvd.mpr ⟨-(ha.choose * x), by
        linear_combination (-x) * ha.choose_spec⟩)
    have h2 : b * x - 1 ≡ -1 [ZMOD l] :=
      (Int.modEq_iff_dvd.mpr ⟨-(hb.choose * x), by
        linear_combination (-x) * hb.choose_spec⟩)
    simpa using h1.mul h2
  refine ⟨one, fun h => ?_⟩
  have d : (l : ℤ) ∣ 1 := by simpa using (one.symm.trans h).symm.dvd
  exact hl.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) d)

/-- Step 2. The primes of `m` are shared out: `v` takes the prime powers whose primes divide `a`, and
`u` takes the others. -/
lemma share {a b : ℤ} (h : IsCoprime a b) {m : ℕ} (hm : 1 ≤ m) :
    ∃ u v : ℕ, m = u * v ∧ IsCoprime (u : ℤ) v ∧ IsCoprime a u ∧ IsCoprime b v := by
  classical
  set q : ℕ → ℕ := fun p => p ^ m.factorization p with hq
  have prime : ∀ p ∈ m.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  refine ⟨∏ p ∈ m.primeFactors.filter (fun p : ℕ => ¬ (p : ℤ) ∣ a), q p,
    ∏ p ∈ m.primeFactors.filter (fun p : ℕ => (p : ℤ) ∣ a), q p, ?_, ?_, ?_, ?_⟩
  · rw [mul_comm, Finset.prod_filter_mul_prod_filter_not]
    simp only [hq]
    exact Nat.prod_primeFactors_pow_factorization (by omega : m ≠ 0)
  · rw [Nat.isCoprime_iff_coprime]
    refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun p' hp' => ?_
    obtain ⟨hp, na⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp', da⟩ := Finset.mem_filter.mp hp'
    refine Nat.Coprime.pow _ _ ((Nat.coprime_primes (prime p hp) (prime p' hp')).mpr ?_)
    rintro rfl
    exact na da
  · rw [Nat.cast_prod]
    refine IsCoprime.prod_right fun p hp => ?_
    obtain ⟨hp, na⟩ := Finset.mem_filter.mp hp
    rw [hq, Nat.cast_pow]
    exact ((Nat.prime_iff_prime_int.mp (prime p hp)).coprime_iff_not_dvd.mpr na).symm.pow_right
  · rw [Nat.cast_prod]
    refine IsCoprime.prod_right fun p hp => ?_
    obtain ⟨hp, da⟩ := Finset.mem_filter.mp hp
    have pp := Nat.prime_iff_prime_int.mp (prime p hp)
    -- `p` divides `a`, so it does not divide `b`
    have nb : ¬ (p : ℤ) ∣ b := fun db => pp.not_isUnit (h.isUnit_of_dvd' da db)
    rw [hq, Nat.cast_pow]
    exact (pp.coprime_iff_not_dvd.mpr nb).symm.pow_right

/-- `x.nt.remainders.two-fractions.solution`: the solution, with the reformulation by primes. -/
theorem two_fractions (a b : ℤ) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    (∀ x : ℤ, ((C a * X - 1) * (C b * X - 1) : ℤ[X]).eval x = (a * x - 1) * (b * x - 1)) ∧
    (¬ ∃ x : ℤ, ((C a * X - 1) * (C b * X - 1) : ℤ[X]).eval x = 0) ∧
    ((∀ m : ℕ, 1 ≤ m → ∃ x : ℤ, ((C a * X - 1) * (C b * X - 1) : ℤ[X]).eval x ≡ 0 [ZMOD m]) ↔
      IsCoprime a b) ∧
    (IsCoprime a b ↔ ∀ l : ℕ, l.Prime → ¬ ((l : ℤ) ∣ a ∧ (l : ℤ) ∣ b)) := by
  have ev : ∀ x : ℤ,
      ((C a * X - 1) * (C b * X - 1) : ℤ[X]).eval x = (a * x - 1) * (b * x - 1) := by simp
  have primes : IsCoprime a b ↔ ∀ l : ℕ, l.Prime → ¬ ((l : ℤ) ∣ a ∧ (l : ℤ) ∣ b) := by
    constructor
    · rintro h l hl ⟨da, db⟩
      exact (Nat.prime_iff_prime_int.mp hl).not_isUnit (h.isUnit_of_dvd' da db)
    · intro h
      rw [Int.isCoprime_iff_gcd_eq_one]
      by_contra hg
      obtain ⟨l, hl, d⟩ := Nat.exists_prime_and_dvd hg
      have d : (l : ℤ) ∣ (Int.gcd a b : ℤ) := Int.natCast_dvd_natCast.mpr d
      exact h l hl ⟨d.trans (Int.gcd_dvd_left a b), d.trans (Int.gcd_dvd_right a b)⟩
  refine ⟨ev, ?_, ?_, primes⟩
  · rintro ⟨x, hx⟩
    rw [ev] at hx
    have no : ∀ c : ℤ, 2 ≤ c → c * x - 1 ≠ 0 := fun c hc h => by
      have := Int.le_of_dvd one_pos ⟨x, by linarith⟩
      omega
    rcases mul_eq_zero.mp hx with h | h
    · exact no a ha h
    · exact no b hb h
  · simp only [ev]
    constructor
    · intro h
      refine primes.mpr fun l hl d => ?_
      obtain ⟨x, hx⟩ := h l hl.one_le
      exact (no_root hl d.1 d.2 x).2 hx
    · -- Step 3
      intro h m hm
      obtain ⟨u, v, rfl, uv, au, bv⟩ := share h hm
      obtain ⟨s, hs⟩ := inverse au
      obtain ⟨t, ht⟩ := inverse bv
      obtain ⟨x, xs, xt⟩ := crt uv s t
      refine ⟨x, Int.modEq_zero_iff_dvd.mpr ?_⟩
      rw [Nat.cast_mul]
      exact mul_dvd_mul (dvd_of xs hs) (dvd_of xt ht)

end Arche.Lessons.Next.N5Remainders.EveryModulus
