import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! # An open and closed set of primes comes from an idempotent: expand a power of one

Certificate for `ring.spec.realise.proof-binomial`. The idempotent is the first half of the
binomial expansion of `(a + b) ^ (2n - 1)`. The older certificate `Arche.RingSpectrum.realise` uses
Bézout for powers instead. -/

namespace Arche.Lessons.Next.N1Shape.Binomial

open PrimeSpectrum Finset Polynomial

variable {R : Type*} [CommRing R]

/-- The prime ideals that do not contain `a`. -/
def D (a : R) : Set (PrimeSpectrum R) := {P | a ∉ P.asIdeal}

/-- The first half: in each term the exponent of `a` is at least `n`. -/
def first (a b : R) (n : ℕ) : R :=
  ∑ k ∈ range n, ((2 * n - 1).choose k : R) * a ^ (2 * n - 1 - k) * b ^ k

/-- The second half: in each term the exponent of `b` is at least `n`. -/
def second (a b : R) (n : ℕ) : R :=
  ∑ k ∈ Ico n (2 * n), ((2 * n - 1).choose k : R) * a ^ (2 * n - 1 - k) * b ^ k

/-- Step 1: two elements with the right values and the sum one. -/
theorem values (U : Set (PrimeSpectrum R)) (hU : IsClopen U) :
    ∃ a b : R, a + b = 1 ∧ (∀ P ∉ U, a ∈ P.asIdeal) ∧ (∀ P ∈ U, b ∈ P.asIdeal) := by
  obtain ⟨J, hJ⟩ := (isClosed_iff_zeroLocus_ideal U).1 hU.1
  obtain ⟨I, hI⟩ := (isClosed_iff_zeroLocus_ideal Uᶜ).1 hU.2.isClosed_compl
  have none : I ⊔ J = ⊤ := by
    apply zeroLocus_empty_iff_eq_top.1
    apply Set.eq_empty_of_forall_notMem
    intro P hP
    have h1 : P ∈ Uᶜ := hI ▸ fun x hx => hP (Ideal.mem_sup_left hx)
    have h2 : P ∈ U := hJ ▸ fun x hx => hP (Ideal.mem_sup_right hx)
    exact h1 h2
  obtain ⟨a, ha, b, hb, sum⟩ := Submodule.mem_sup.1 ((Ideal.eq_top_iff_one _).1 none)
  refine ⟨a, b, sum, fun P hP => ?_, fun P hP => ?_⟩
  · have : P ∈ zeroLocus (I : Set R) := hI ▸ hP
    exact this ha
  · have : P ∈ zeroLocus (J : Set R) := hJ ▸ hP
    exact this hb

/-- Step 1: the product is zero at every point, so it is nilpotent. -/
theorem power (U : Set (PrimeSpectrum R)) {a b : R} (ha : ∀ P ∉ U, a ∈ P.asIdeal)
    (hb : ∀ P ∈ U, b ∈ P.asIdeal) : ∃ n, 1 ≤ n ∧ (a * b) ^ n = 0 := by
  have nil : IsNilpotent (a * b) := nilpotent_iff_mem_prime.2 fun Q hQ => by
    by_cases h : (⟨Q, hQ⟩ : PrimeSpectrum R) ∈ U
    · exact Q.mul_mem_left a (hb _ h)
    · exact Q.mul_mem_right b (ha _ h)
  obtain ⟨n, hn⟩ := nil
  exact ⟨n + 1, by omega, by rw [pow_succ, hn, zero_mul]⟩

/-- Step 2: the expansion of a power of one. -/
theorem expand {a b : R} (sum : a + b = 1) {n : ℕ} (hn : 1 ≤ n) :
    first a b n + second a b n = 1 := by
  have h : (b + a) ^ (2 * n - 1) = 1 := by rw [add_comm, sum, one_pow]
  rw [add_pow, show 2 * n - 1 + 1 = 2 * n by omega] at h
  rw [first, second, Finset.sum_range_add_sum_Ico _ (by omega), ← h]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- Step 2: `aⁿ` divides the first half. -/
theorem dvd_first (a b : R) (n : ℕ) : a ^ n ∣ first a b n :=
  Finset.dvd_sum fun k hk => by
    have := Finset.mem_range.1 hk
    exact ((pow_dvd_pow a (by omega)).mul_left _).mul_right _

/-- Step 2: `bⁿ` divides the second half. -/
theorem dvd_second (a b : R) (n : ℕ) : b ^ n ∣ second a b n :=
  Finset.dvd_sum fun _ hk => (pow_dvd_pow b (Finset.mem_Ico.1 hk).1).mul_left _

/-- Step 3. -/
theorem idempotent {a b : R} (sum : a + b = 1) {n : ℕ} (hn : 1 ≤ n) (zero : (a * b) ^ n = 0) :
    first a b n ^ 2 = first a b n ∧ second a b n = 1 - first a b n := by
  have add := expand sum hn
  have mul : first a b n * second a b n = 0 := by
    have := mul_dvd_mul (dvd_first a b n) (dvd_second a b n)
    rwa [← mul_pow, zero, zero_dvd_iff] at this
  exact ⟨by linear_combination first a b n * add - mul, by linear_combination add⟩

/-- Step 4: the first half has the right values. -/
theorem sides (U : Set (PrimeSpectrum R)) {a b : R} (sum : a + b = 1)
    (ha : ∀ P ∉ U, a ∈ P.asIdeal) (hb : ∀ P ∈ U, b ∈ P.asIdeal) {n : ℕ} (hn : 1 ≤ n)
    (zero : (a * b) ^ n = 0) :
    D (first a b n) = U ∧ D (1 - first a b n) = Uᶜ := by
  have out : ∀ P ∉ U, first a b n ∈ P.asIdeal := fun P hP =>
    P.asIdeal.mem_of_dvd (dvd_first a b n) (P.asIdeal.pow_mem_of_mem (ha P hP) n hn)
  have inn : ∀ P ∈ U, 1 - first a b n ∈ P.asIdeal := fun P hP => by
    rw [← (idempotent sum hn zero).2]
    exact P.asIdeal.mem_of_dvd (dvd_second a b n) (P.asIdeal.pow_mem_of_mem (hb P hP) n hn)
  have both : ∀ P : PrimeSpectrum R, first a b n ∈ P.asIdeal → 1 - first a b n ∉ P.asIdeal :=
    fun P h1 h2 => P.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (by
      simpa using P.asIdeal.add_mem h1 h2))
  constructor
  · ext P
    exact ⟨fun h => by_contra fun hP => h (out P hP), fun hP h => both P h (inn P hP)⟩
  · ext P
    exact ⟨fun h hP => h (inn P hP), fun hP => both P (out P hP)⟩

/-- The point `(2)` of the spectrum of `ℤ/72`, as the set of all even classes. -/
theorem example_ideal (P : PrimeSpectrum (ZMod 72)) :
    ((3 : ZMod 72) ∉ P.asIdeal ↔ P.asIdeal = Ideal.span {2}) ∧
    ((-2 : ZMod 72) ∈ P.asIdeal ↔ P.asIdeal = Ideal.span {2}) := by
  have one : ∀ x y : ZMod 72, x ∈ P.asIdeal → y ∈ P.asIdeal → x + y ≠ 1 := fun x y hx hy h =>
    P.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (h ▸ P.asIdeal.add_mem hx hy))
  have split : (2 : ZMod 72) ∈ P.asIdeal ∨ (3 : ZMod 72) ∈ P.asIdeal := by
    have h : ((2 : ZMod 72) * 3) ^ 3 ∈ P.asIdeal := by
      rw [show ((2 : ZMod 72) * 3) ^ 3 = 0 by decide]
      exact P.asIdeal.zero_mem
    exact P.isPrime.mem_or_mem (P.isPrime.mem_of_pow_mem _ h)
  have two : (2 : ZMod 72) ∈ P.asIdeal ↔ P.asIdeal = Ideal.span {2} := by
    constructor
    · intro h
      apply le_antisymm
      · intro x hx
        have cases : ∀ x : ZMod 72, (∃ y, x = 2 * y) ∨ ∃ y, x + 2 * y = 1 := by decide +kernel
        rcases cases x with ⟨y, rfl⟩ | ⟨y, hy⟩
        · exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
        · exact (one _ _ hx (P.asIdeal.mul_mem_right y h) hy).elim
      · exact (Ideal.span_singleton_le_iff_mem _).2 h
    · intro h
      rw [h]
      exact Ideal.mem_span_singleton_self _
  refine ⟨⟨fun h => two.1 (split.resolve_right h), fun h h3 => ?_⟩, by rw [neg_mem_iff, two]⟩
  exact one 3 (-2) h3 (neg_mem (two.2 h)) (by decide)

/-- The second example: in `ℤ[X]/((X² - X)²)` the values `a = X`, `b = 1 - X` and `n = 2` give the
idempotent `3X² - 2X³`, but no power `X ^ k` with `k ≥ 1` is idempotent. -/
theorem second_example (q : ℤ[X] →+* ℤ[X] ⧸ Ideal.span {((X ^ 2 - X) ^ 2 : ℤ[X])})
    (hq : q = Ideal.Quotient.mk _) :
    q X + q (1 - X) = 1 ∧ (q X * q (1 - X)) ^ 2 = 0 ∧
    first (q X) (q (1 - X)) 2 = q (3 * X ^ 2 - 2 * X ^ 3) ∧
    q (3 * X ^ 2 - 2 * X ^ 3) ^ 2 = q (3 * X ^ 2 - 2 * X ^ 3) ∧
    ∀ k : ℕ, 1 ≤ k → (q X ^ k) ^ 2 ≠ q X ^ k := by
  have sum : q X + q (1 - X) = 1 := by rw [← map_add, ← map_one q]; congr 1; ring
  have zero : (q X * q (1 - X)) ^ 2 = 0 := by
    rw [← map_mul, ← map_pow, hq]
    refine Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 (dvd_of_eq ?_))
    ring
  have e : first (q X) (q (1 - X)) 2 = q (3 * X ^ 2 - 2 * X ^ 3) := by
    simp only [first, sum_range_succ, sum_range_zero, map_sub, map_mul, map_pow, map_one, map_ofNat]
    norm_num
    ring
  refine ⟨sum, zero, e, e ▸ (idempotent sum (by norm_num) zero).1, fun k hk h => ?_⟩
  -- `(X - 1)²` would divide `X ^ (2k) - X ^ k`, whose derivative at `1` is `k`
  have h0 : q ((X ^ k) ^ 2 - X ^ k) = 0 := by rw [map_sub, map_pow, map_pow, h, sub_self]
  rw [hq] at h0
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 h0)
  have h1 := congrArg (fun f : ℤ[X] => (derivative f).eval 1) hg
  simp [derivative_pow] at h1
  omega

/-- Certifies `ring.spec.realise.proof-binomial`: each open and closed set is `D e` for an
idempotent `e`, and `D (1 - e)` is its complement. The idempotent is the first half of the
binomial expansion, for all `a`, `b`, `n` as in Step 1. The last two parts are the
examples in `ℤ/72` and in `ℤ[X]/((X² - X)²)`. -/
theorem realise :
    (∀ (R : Type*) [CommRing R] (U : Set (PrimeSpectrum R)), IsClopen U →
      ∃ e : R, e ^ 2 = e ∧ D e = U ∧ D (1 - e) = Uᶜ) ∧
    (∀ (R : Type*) [CommRing R] (U : Set (PrimeSpectrum R)) (a b : R) (n : ℕ), a + b = 1 →
      (∀ P ∉ U, a ∈ P.asIdeal) → (∀ P ∈ U, b ∈ P.asIdeal) → 1 ≤ n → (a * b) ^ n = 0 →
      first a b n ^ 2 = first a b n ∧ D (first a b n) = U ∧ D (1 - first a b n) = Uᶜ) ∧
    ((3 : ZMod 72) + -2 = 1 ∧ ((3 : ZMod 72) * -2) ^ 3 = 0 ∧ first (3 : ZMod 72) (-2) 3 = 9 ∧
      (9 : ZMod 72) ^ 2 = 9 ∧ (3 : ℤ) ^ 5 - 5 * 3 ^ 4 * 2 + 10 * 3 ^ 3 * 2 ^ 2 = 513 ∧
      ∃ P : PrimeSpectrum (ZMod 72), P.asIdeal = Ideal.span {2} ∧ D (9 : ZMod 72) = {P} ∧
        (3 : ZMod 72) ∉ P.asIdeal ∧ (-2 : ZMod 72) ∈ P.asIdeal ∧
        ∀ Q, Q ≠ P → (3 : ZMod 72) ∈ Q.asIdeal ∧ (-2 : ZMod 72) ∉ Q.asIdeal) ∧
    (let q := Ideal.Quotient.mk (Ideal.span {((X ^ 2 - X) ^ 2 : ℤ[X])});
      q X + q (1 - X) = 1 ∧ (q X * q (1 - X)) ^ 2 = 0 ∧
      first (q X) (q (1 - X)) 2 = q (3 * X ^ 2 - 2 * X ^ 3) ∧
      q (3 * X ^ 2 - 2 * X ^ 3) ^ 2 = q (3 * X ^ 2 - 2 * X ^ 3) ∧
      ∀ k : ℕ, 1 ≤ k → (q X ^ k) ^ 2 ≠ q X ^ k) := by
  have sum : (3 : ZMod 72) + -2 = 1 := by decide
  have zero : ((3 : ZMod 72) * -2) ^ 3 = 0 := by decide
  have nine : first (3 : ZMod 72) (-2) 3 = 9 := by decide +kernel
  refine ⟨fun R _ U hU => ?_, fun R _ U a b n sum ha hb hn zero =>
      ⟨(idempotent sum hn zero).1, sides U sum ha hb hn zero⟩,
    ⟨sum, zero, nine, by decide, by norm_num, ?_⟩, second_example _ rfl⟩
  · obtain ⟨a, b, sum, ha, hb⟩ := values U hU
    obtain ⟨n, hn, zero⟩ := power U ha hb
    exact ⟨_, (idempotent sum hn zero).1, sides U sum ha hb hn zero⟩
  · -- the point `(2)` is the kernel of the reduction modulo `2`
    let r : ZMod 72 →+* ZMod 2 := ZMod.castHom (by decide) _
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let P : PrimeSpectrum (ZMod 72) := ⟨RingHom.ker r, RingHom.ker_isPrime r⟩
    have hb : (-2 : ZMod 72) ∈ P.asIdeal := (RingHom.mem_ker (f := r)).2 (by decide +revert)
    have hP := (example_ideal P).2.1 hb
    have only : ∀ Q : PrimeSpectrum (ZMod 72), Q.asIdeal = Ideal.span {2} → Q = P :=
      fun Q hQ => PrimeSpectrum.ext (hQ.trans hP.symm)
    have ha : ∀ Q, Q ≠ P → (3 : ZMod 72) ∈ Q.asIdeal := fun Q hQ =>
      by_contra fun h => hQ (only Q ((example_ideal Q).1.1 h))
    refine ⟨P, hP, ?_, (example_ideal P).1.2 hP, hb, fun Q hQ =>
      ⟨ha Q hQ, fun h => hQ (only Q ((example_ideal Q).2.1 h))⟩⟩
    rw [← nine]
    refine (sides {P} sum (fun Q hQ => ha Q hQ) (fun Q hQ => ?_) (by norm_num) zero).1
    rw [Set.mem_singleton_iff.1 hQ]
    exact hb

end Arche.Lessons.Next.N1Shape.Binomial
