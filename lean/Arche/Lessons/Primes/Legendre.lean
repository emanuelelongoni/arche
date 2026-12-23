import Mathlib
namespace Arche.Lessons.Primes.Legendre
open Nat Finset
variable {p : ℕ}

-- Accumulate the multiples in increasing order. The j-th contributes 1 + v_p(j).
lemma strip (hp : p.Prime) (n : ℕ) :
    (n !).factorization p = n / p + ((n / p)!).factorization p := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [factorial_succ, Nat.factorization_mul (by omega) (factorial_ne_zero _),
      Finsupp.add_apply, ih, Nat.succ_div]
    split
    next h =>
      have he : n + 1 = p * (n / p + 1) := by
        rw [← Nat.succ_div_of_dvd h, Nat.mul_div_cancel' h]
      have hv : (n + 1).factorization p = 1 + (n / p + 1).factorization p := by
        rw [he, Nat.factorization_mul hp.ne_zero (Nat.succ_ne_zero (n/p)), Finsupp.add_apply,
          hp.factorization_self]
      rw [hv, factorial_succ, Nat.factorization_mul (Nat.succ_ne_zero (n/p)) (factorial_ne_zero _),
        Finsupp.add_apply, Nat.succ_eq_add_one]
      omega
    next h => simp [factorization_eq_zero_of_not_dvd h]

lemma floors (hp : p.Prime) (n k : ℕ) (hk : n < p ^ (k+1)) :
    (n !).factorization p = ∑ i ∈ range k, n / p^(i+1) := by
  induction n using Nat.strong_induction_on generalizing k with
  | ind n ih =>
    by_cases hn : n = 0
    · simp [hn]
    rw [strip hp]
    cases k with
    | zero => simp [Nat.div_eq_of_lt (show n < p by simpa using hk)]
    | succ k =>
      have hm : n / p < p^(k+1) := (Nat.div_lt_iff_lt_mul hp.pos).2 (by
        rwa [pow_succ p (k+1)] at hk)
      rw [ih _ (Nat.div_lt_self (by omega) hp.one_lt) k hm, sum_range_succ']
      simp only [Nat.div_div_eq_div_mul, zero_add, pow_one, pow_succ' p ( _ + 1)]
      omega

lemma digitEq (hp : p.Prime) (n : ℕ) :
    (p-1) * (n !).factorization p + (p.digits n).sum = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · simp [hn]
    have h := ih _ (Nat.div_lt_self (by omega) hp.one_lt)
    rw [strip hp, digits_def' hp.one_lt (by omega), List.sum_cons, mul_add,
      Nat.sub_mul, one_mul]
    have := Nat.mod_add_div n p
    have := Nat.le_mul_of_pos_left (n/p) hp.pos
    omega

/-- nt.primes.legendre.proof-remove-the-last-digit -/
theorem legendre (hp : p.Prime) (n k : ℕ) (hk : n < p^(k+1)) :
    (n !).factorization p = ∑ i ∈ range k, n / p^(i+1) ∧
    (n !).factorization p = (n - (p.digits n).sum) / (p-1) := by
  refine ⟨floors hp n k hk, ?_⟩
  have h := digitEq hp n
  rw [show n - (p.digits n).sum = (p-1) * (n !).factorization p by omega,
    Nat.mul_div_cancel_left _ (Nat.sub_pos_of_lt hp.one_lt)]

def carry (p m n : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => if p ≤ m / p^i % p + n / p^i % p + carry p m n i then 1 else 0

lemma remainder (hp : 0 < p) (m n i : ℕ) :
    carry p m n i = if p^i ≤ m % p^i + n % p^i then 1 else 0 := by
  induction i with
  | zero => simp [carry, Nat.mod_one]
  | succ i ih =>
    have hq : 0 < p^i := pow_pos hp _
    obtain ⟨u, hu, he⟩ : ∃ u < p^i, m % p^i + n % p^i = p^i * carry p m n i + u := by
      have := Nat.mod_lt m hq
      have := Nat.mod_lt n hq
      rw [ih]
      split
      · rw [mul_one]
        exact ⟨(m % p^i + n % p^i) - p^i, by omega, by omega⟩
      · rw [mul_zero]
        exact ⟨m % p^i + n % p^i, by omega, by omega⟩
    rw [carry, pow_succ, Nat.mod_mul, Nat.mod_mul]
    have aux (a b : ℕ) :
        p^i * p ≤ m % p^i + p^i*a + (n % p^i + p^i*b) ↔
        p ≤ a+b+carry p m n i := by
      rw [show m % p^i + p^i*a + (n % p^i + p^i*b) =
        p^i*(a+b+carry p m n i)+u by linarith]
      constructor
      · intro h
        by_contra! h'
        have := Nat.mul_le_mul_left (p^i) h'
        rw [Nat.mul_succ] at this
        omega
      · exact fun h => le_trans (Nat.mul_le_mul_left _ h) (by omega)
    simp only [aux]

lemma position (hp : 0 < p) (m n i : ℕ) :
    (m+n)/p^i = m/p^i + n/p^i + carry p m n i := by
  rw [Nat.add_div (pow_pos hp i), remainder hp]

/-- nt.primes.kummer.proof-one-position-at-a-time -/
theorem kummer (hp : p.Prime) (m n k : ℕ) (hk : m+n < p^(k+1)) :
    ((m+n).choose m).factorization p = ∑ i ∈ range k, carry p m n (i+1) := by
  have h := choose_mul_factorial_mul_factorial (Nat.le_add_right m n)
  rw [Nat.add_sub_cancel_left] at h
  have hc := (choose_pos (Nat.le_add_right m n)).ne'
  apply_fun fun x : ℕ => x.factorization p at h
  simp only [Nat.factorization_mul (mul_ne_zero hc (factorial_ne_zero m)) (factorial_ne_zero n),
    Nat.factorization_mul hc (factorial_ne_zero m), Finsupp.add_apply,
    floors hp (m+n) k hk, floors hp m k (by omega), floors hp n k (by omega),
    position hp.pos m n, sum_add_distrib] at h
  omega

def column (b : ℕ) := (List.range 4).map fun i => carry b 3 7 (i+1)
def addition (b w : ℕ) := [3,7,10].map fun x =>
  (List.range w).reverse.map fun i => x / b^i % b

/-- nt.primes.eg-carries -/
theorem exampleCarries :
    choose 10 3 = 120 ∧ (∀ p : ℕ, p.Prime → 10 < p → ¬ p ∣ 10 !) ∧
    addition 2 4 = [[0,0,1,1],[0,1,1,1],[1,0,1,0]] ∧
    addition 3 3 = [[0,1,0],[0,2,1],[1,0,1]] ∧
    addition 5 2 = [[0,3],[1,2],[2,0]] ∧ addition 7 2 = [[0,3],[1,0],[1,3]] ∧
    [2,3,5,7].map column = [[1,1,1,0],[0,1,0,0],[1,0,0,0],[0,0,0,0]] ∧
    [2,3,5,7].map (choose 10 3).factorization = [3,1,1,0] ∧
    2^3*3*5 = 120 ∧ (10 !).factorization 2 = 8 ∧
    (10 - (digits 2 10).sum)/(2-1) = 8 ∧
    (3 !).factorization 2 = 1 ∧ (7 !).factorization 2 = 4 ∧ 8-1-4 = 3 := by
  refine ⟨by decide, fun p hp h => mt hp.dvd_factorial.mp (by omega),
    by decide, by decide, by decide, by decide, by decide, ?_, by decide, ?_, ?_, ?_, ?_, by decide⟩
  · change [((3+7).choose 3).factorization 2, ((3+7).choose 3).factorization 3,
      ((3+7).choose 3).factorization 5, ((3+7).choose 3).factorization 7] = _
    rw [kummer prime_two 3 7 4 (by decide), kummer prime_three 3 7 4 (by decide),
      kummer (show Nat.Prime 5 by decide) 3 7 4 (by decide),
      kummer (show Nat.Prime 7 by decide) 3 7 4 (by decide)]
    decide
  · rw [floors prime_two 10 3 (by decide)]; decide
  · rw [← (legendre prime_two 10 3 (by decide)).2, floors prime_two 10 3 (by decide)]
    decide
  · rw [floors prime_two 3 1 (by decide)]; decide
  · rw [floors prime_two 7 2 (by decide)]; decide

end Arche.Lessons.Primes.Legendre
