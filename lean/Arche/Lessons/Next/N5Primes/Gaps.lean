import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic
import Arche.Lessons.Primes.Elementary
import Arche.Lessons.Primes.CentralBinomial
import Arche.Lessons.Primes.Bertrand
import Arche.Lessons.ElementaryPrimes.Chebyshev

/-! A gap that comes early (`nt.spread.gap`), pairs with prime sums (`nt.spread.pairs`), and
fifteen primes up to one hundred (`nt.spread.eg-fifteen`). -/

namespace Arche.Lessons.Next.N5Primes.Gaps
open Finset

/-! ### The gap -/

/-- The product of all primes up to `k`. -/
def P (k : ℕ) : ℕ := ∏ p ∈ Icc 1 k with p.Prime, p

/-- A number is composite if it is a product of two numbers greater than `1`. -/
def Composite (n : ℕ) : Prop := ∃ a b, 1 < a ∧ 1 < b ∧ n = a * b

lemma composite_of_dvd {n d : ℕ} (h1 : 1 < d) (h2 : d < n) (h : d ∣ n) : Composite n := by
  obtain ⟨b, rfl⟩ := h
  refine ⟨d, b, h1, ?_, rfl⟩
  by_contra! hb
  have := Nat.mul_le_mul_left d hb
  omega

lemma P_pos (k : ℕ) : 0 < P k := prod_pos fun _ hp => (mem_filter.mp hp).2.pos

/-- Step 1. -/
lemma composite {k j : ℕ} (h2 : 2 ≤ j) (hj : j ≤ k) : Composite (P k + j) := by
  obtain ⟨q, h1, hq, -, prime, -⟩ := Primes.Elementary.leastDivisor j h2
  have le : q ≤ j := Nat.le_of_dvd (by omega) hq
  have hP : q ∣ P k :=
    dvd_prod_of_mem (fun p => p) (mem_filter.mpr ⟨mem_Icc.mpr ⟨h1.le, le.trans hj⟩, prime⟩)
  have := P_pos k
  exact composite_of_dvd h1 (by omega) (dvd_add hP hq)

lemma P_eq (k : ℕ) : P k = primorial k := by
  unfold P primorial
  congr 1
  ext p
  simp only [mem_filter, mem_Icc, mem_range]
  constructor
  · rintro ⟨h, hp⟩; exact ⟨by omega, hp⟩
  · rintro ⟨h, hp⟩; exact ⟨⟨hp.pos, by omega⟩, hp⟩

/-- nt.spread.gap.proof. With the numbers for `k = 13`, and the gap from the factorial. -/
theorem gap :
    (∀ k, 2 ≤ k → (∀ n ∈ Icc (P k + 2) (P k + k), Composite n) ∧
      (Icc (P k + 2) (P k + k)).card = k - 1 ∧ P k ≤ 4 ^ k) ∧
    (P 13 = 30030 ∧ ∀ n ∈ Icc 30032 30043, Composite n) ∧
    (Nat.factorial 13 = 6227020800 ∧
      (∀ n ∈ Icc (Nat.factorial 13 + 2) (Nat.factorial 13 + 13), Composite n) ∧
      (Icc (Nat.factorial 13 + 2) (Nat.factorial 13 + 13)).card = (Icc 30032 30043).card) := by
  have main : ∀ k, ∀ n ∈ Icc (P k + 2) (P k + k), Composite n := by
    intro k n hn
    obtain ⟨h1, h2⟩ := mem_Icc.mp hn
    obtain ⟨j, rfl⟩ : ∃ j, n = P k + j := ⟨n - P k, by omega⟩
    exact composite (by omega) (by omega)
  have e : P 13 = 30030 := by decide +kernel
  have f : Nat.factorial 13 = 6227020800 := by decide +kernel
  refine ⟨fun k _ => ⟨main k, by rw [Nat.card_Icc]; omega, ?_⟩, ⟨e, ?_⟩, f, ?_, ?_⟩
  · rw [P_eq]
    exact Primes.CentralBinomial.chebyshev k
  · have := main 13
    rw [e] at this
    exact this
  · intro n hn
    obtain ⟨h1, h2⟩ := mem_Icc.mp hn
    obtain ⟨j, rfl⟩ : ∃ j, n = Nat.factorial 13 + j := ⟨n - Nat.factorial 13, by omega⟩
    have := Nat.factorial_pos 13
    exact composite_of_dvd (d := j) (by omega) (by omega)
      (dvd_add (Nat.dvd_factorial (by omega) (by omega)) dvd_rfl)
  · rw [Nat.card_Icc, Nat.card_Icc]
    omega

/-! ### The pairs -/

/-- The set `S` is divided into the pairs in `T`, and the sum of each pair is a prime. -/
def PrimePairs (S : Finset ℕ) (T : Finset (Finset ℕ)) : Prop :=
  (∀ t ∈ T, ∃ a b, a ≠ b ∧ t = {a, b} ∧ (a + b).Prime) ∧
    (∀ t ∈ T, ∀ t' ∈ T, t ≠ t' → Disjoint t t') ∧ T.biUnion id = S

/-- The pairs `{k, p - k}`, for `k` from `a` to `b`. -/
def fold (p a b : ℕ) : Finset (Finset ℕ) := (Icc a b).image fun k => {k, p - k}

/-- Step 2. If `a + b = p` is an odd prime, the numbers from `a` to `b` are folded into pairs. -/
lemma fold_pairs {p a b : ℕ} (hp : p.Prime) (odd : Odd p) (h : a + b = p) :
    PrimePairs (Icc a b) (fold p a b) := by
  have o := Nat.odd_iff.mp odd
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨k, hk, rfl⟩ := mem_image.mp ht
    obtain ⟨h1, h2⟩ := mem_Icc.mp hk
    exact ⟨k, p - k, by omega, rfl, by rwa [show k + (p - k) = p by omega]⟩
  · intro t ht t' ht' ne
    obtain ⟨k, hk, rfl⟩ := mem_image.mp ht
    obtain ⟨l, hl, rfl⟩ := mem_image.mp ht'
    rw [mem_Icc] at hk hl
    have hkl : k ≠ l := fun e => ne (by rw [e])
    have hkl' : k ≠ p - l := fun e => ne (by
      rw [e, show p - (p - l) = l by omega]; exact pair_comm _ _)
    rw [disjoint_left]
    intro x hx hx'
    simp only [mem_insert, mem_singleton] at hx hx'
    omega
  · ext x
    simp only [fold, mem_biUnion, mem_image, mem_Icc, id]
    constructor
    · rintro ⟨_, ⟨k, hk, rfl⟩, hx⟩
      simp only [mem_insert, mem_singleton] at hx
      omega
    · intro hx
      exact ⟨_, ⟨x, hx, rfl⟩, by simp⟩

/-- Two divisions of two disjoint sets. -/
lemma union_pairs {S S' : Finset ℕ} {T T' : Finset (Finset ℕ)} (h : PrimePairs S T)
    (h' : PrimePairs S' T') (d : Disjoint S S') : PrimePairs (S ∪ S') (T ∪ T') := by
  have cross : ∀ t ∈ T, ∀ t' ∈ T', Disjoint t t' := fun t ht t' ht' =>
    d.mono (h.2.2 ▸ subset_biUnion_of_mem id ht) (h'.2.2 ▸ subset_biUnion_of_mem id ht')
  refine ⟨fun t ht => (mem_union.mp ht).elim (h.1 t) (h'.1 t), fun t ht t' ht' ne => ?_, ?_⟩
  · rcases mem_union.mp ht with a | a <;> rcases mem_union.mp ht' with b | b
    · exact h.2.1 t a t' b ne
    · exact cross t a t' b
    · exact (cross t' b t a).symm
    · exact h'.2.1 t a t' b ne
  · rw [union_biUnion, h.2.2, h'.2.2]

/-- The number of pairs is half the number of elements. -/
lemma count {S : Finset ℕ} {T : Finset (Finset ℕ)} (h : PrimePairs S T) : S.card = 2 * T.card := by
  rw [← h.2.2, card_biUnion (t := id) (fun t ht t' ht' ne => h.2.1 t ht t' ht' ne),
    sum_const_nat (m := 2) (fun t ht => ?_), mul_comm]
  obtain ⟨a, b, ne, rfl, -⟩ := h.1 t ht
  exact card_pair ne

/-- The induction, with the empty set for `n = 0`. -/
lemma exists_pairs (n : ℕ) : ∃ T, PrimePairs (Icc 1 (2 * n)) T := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨∅, by simp [PrimePairs]⟩
    -- Step 1
    obtain ⟨p, hp, h1, h2⟩ := Primes.Bertrand.bertrand (2 * n) (by omega)
    have h3 : p ≠ 2 * (2 * n) := by
      rintro rfl
      exact Nat.not_prime_mul (by norm_num) (by omega) hp
    have odd : Odd p := hp.odd_of_ne_two (by omega)
    have o := Nat.odd_iff.mp odd
    -- Step 2
    have upper := fold_pairs (a := p - 2 * n) (b := 2 * n) hp odd (by omega)
    -- Step 3
    obtain ⟨m, hm⟩ : ∃ m, p - 2 * n - 1 = 2 * m := ⟨(p - 2 * n - 1) / 2, by omega⟩
    obtain ⟨T, lower⟩ := ih m (by omega)
    have d : Disjoint (Icc 1 (2 * m)) (Icc (p - 2 * n) (2 * n)) := by
      rw [disjoint_left]
      intro x hx hx'
      rw [mem_Icc] at hx hx'
      omega
    have e : Icc 1 (2 * m) ∪ Icc (p - 2 * n) (2 * n) = Icc 1 (2 * n) := by
      ext x
      simp only [mem_union, mem_Icc]
      omega
    exact ⟨_, e ▸ union_pairs lower upper d⟩

/-- nt.spread.pairs.proof. For each `n` there are `n` disjoint pairs that fill `1, …, 2n` and have
prime sums. The divisions named in the statement and in the remark are included. -/
theorem pairs :
    (∀ n, 1 ≤ n → ∃ T, PrimePairs (Icc 1 (2 * n)) T ∧ T.card = n) ∧
    PrimePairs (Icc 1 10) {{1, 10}, {2, 9}, {3, 8}, {4, 7}, {5, 6}} ∧
    PrimePairs (Icc 1 8) {{3, 8}, {4, 7}, {5, 6}, {1, 2}} ∧
    PrimePairs (Icc 1 100) (fold 101 1 100) ∧
    (PrimePairs (Icc 5 24) (fold 29 5 24) ∧ PrimePairs (Icc 1 4) (fold 5 1 4) ∧
      PrimePairs (Icc 1 24) (fold 5 1 4 ∪ fold 29 5 24)) := by
  have p29 := fold_pairs (p := 29) (a := 5) (b := 24) (by norm_num) (by decide) (by norm_num)
  have p5 := fold_pairs (p := 5) (a := 1) (b := 4) (by norm_num) (by decide) (by norm_num)
  have p11 := fold_pairs (p := 11) (a := 1) (b := 10) (by norm_num) (by decide) (by norm_num)
  have p11' := fold_pairs (p := 11) (a := 3) (b := 8) (by norm_num) (by decide) (by norm_num)
  have p3 := fold_pairs (p := 3) (a := 1) (b := 2) (by norm_num) (by decide) (by norm_num)
  refine ⟨fun n _ => ?_, ?_, ?_, ?_, p29, p5, ?_⟩
  · obtain ⟨T, h⟩ := exists_pairs n
    have := count h
    rw [Nat.card_Icc] at this
    exact ⟨T, h, by omega⟩
  · rwa [show fold 11 1 10 = {{1, 10}, {2, 9}, {3, 8}, {4, 7}, {5, 6}} by decide +kernel] at p11
  · have h := union_pairs p11' p3 (by decide +kernel)
    rwa [show fold 11 3 8 ∪ fold 3 1 2 = {{3, 8}, {4, 7}, {5, 6}, {1, 2}} by decide +kernel,
      show Icc 3 8 ∪ Icc 1 2 = Icc 1 8 by decide +kernel] at h
  · exact fold_pairs (by norm_num) (by decide) (by norm_num)
  · have h := union_pairs p5 p29 (by decide +kernel)
    rwa [show Icc 1 4 ∪ Icc 5 24 = Icc 1 24 by decide +kernel] at h

/-! ### Fifteen primes -/

/-- The least number that all of `1, …, 100` divide. -/
def L : ℕ := (Icc 1 100).lcm id

/-- A power of a prime that divides a least common multiple divides one of the numbers. -/
lemma pow_dvd_one {p k : ℕ} (hp : p.Prime) (S : Finset ℕ) (h0 : ∀ m ∈ S, m ≠ 0)
    (hS : S.Nonempty) (h : p ^ k ∣ S.lcm id) : ∃ m ∈ S, p ^ k ∣ m := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a => exact ⟨a, by simp, by simpa using h⟩
  | cons a S ha hS ih =>
    rw [cons_eq_insert, lcm_insert, id] at h
    have a0 : a ≠ 0 := h0 a (by simp)
    have s0 : S.lcm id ≠ 0 := by
      rw [Ne, Finset.lcm_eq_zero_iff]
      rintro ⟨m, hm, e⟩
      exact h0 m (by simp [show m ∈ S from hm]) e
    have h' : p ^ k ∣ Nat.lcm a (S.lcm id) := h
    rw [hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero a0 s0), Nat.factorization_lcm a0 s0,
      Finsupp.sup_apply, le_sup_iff] at h'
    rcases h' with l | l
    · exact ⟨a, by simp, (hp.pow_dvd_iff_le_factorization a0).mpr l⟩
    · obtain ⟨m, hm, d⟩ := ih (fun m hm => h0 m (by simp [hm]))
        ((hp.pow_dvd_iff_le_factorization s0).mpr l)
      exact ⟨m, by simp [hm], d⟩

lemma stones {p k : ℕ} (hp : p.Prime) (h : p ^ k ∣ L) :
    (∃ m ∈ Icc 1 100, p ^ k ∣ m) ∧ p ^ k ≤ 100 := by
  obtain ⟨m, hm, d⟩ := pow_dvd_one hp _
    (fun m hm => by have := (mem_Icc.mp hm).1; omega) ⟨1, by simp⟩ h
  obtain ⟨h1, h2⟩ := mem_Icc.mp hm
  exact ⟨⟨m, hm, d⟩, (Nat.le_of_dvd h1 d).trans h2⟩

/-- nt.spread.eg-fifteen. The lower bound for `L` comes from `nt.elementary-primes.chebyshev`; the
bound `15` is derived without a list of primes, and the true values are stated at the end. -/
theorem fifteen :
    2 ^ 98 ≤ L ∧
    ((∀ p : ℕ, p.Prime → p ∣ L → p ≤ 100) ∧
      ∀ p k : ℕ, p.Prime → p ^ k ∣ L → (∃ m ∈ Icc 1 100, p ^ k ∣ m) ∧ p ^ k ≤ 100) ∧
    L ≤ 100 ^ ((Icc 1 100).filter Nat.Prime).card ∧
    (100 ^ 7 = 10 ^ 14 ∧ 10 ^ 14 < 2 ^ 47 ∧ 2 ^ 47 = 140737488355328 ∧ 100 ^ 14 < 2 ^ 94) ∧
    15 ≤ ((Icc 1 100).filter Nat.Prime).card ∧
    ((Icc 1 100).filter Nat.Prime).card = 25 ∧
    L = 2 ^ 6 * 3 ^ 4 * 5 ^ 2 * 7 ^ 2 * ∏ p ∈ Icc 11 97 with p.Prime, p ∧
    L = 69720375229712477164533808935312303556800 ∧
    (Nat.digits 10 L).length = 41 ∧ (Nat.digits 10 (2 ^ 98)).length = 30 := by
  have low : 2 ^ 98 ≤ L := by
    have h := (ElementaryPrimes.Chebyshev.chebyshev 100 (by norm_num)).2.1.1
    rw [show ((100 : ℕ) : ℤ) - 2 = ((98 : ℕ) : ℤ) by norm_num, zpow_natCast] at h
    exact_mod_cast h
  have L0 : L ≠ 0 := by
    have : 0 < 2 ^ 98 := by positivity
    omega
  have small : ∀ p : ℕ, p.Prime → p ∣ L → p ≤ 100 := fun p hp h => by
    simpa using (stones (k := 1) hp (by simpa using h)).2
  have high : L ≤ 100 ^ ((Icc 1 100).filter Nat.Prime).card := by
    calc L = ∏ p ∈ L.primeFactors, p ^ L.factorization p := (Nat.prod_factorization_pow_eq_self L0).symm
      _ ≤ ∏ p ∈ L.primeFactors, 100 := prod_le_prod fun p hp =>
          (stones (Nat.prime_of_mem_primeFactors hp) (Nat.ordProj_dvd L p)).2
      _ = 100 ^ L.primeFactors.card := by rw [prod_const]
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (card_le_card fun p hp => by
          obtain ⟨pp, d, -⟩ := Nat.mem_primeFactors.mp hp
          exact mem_filter.mpr ⟨mem_Icc.mpr ⟨pp.pos, small p pp d⟩, pp⟩)
  have a1 : 100 ^ 7 = 10 ^ 14 := by norm_num
  have a2 : 10 ^ 14 < 2 ^ 47 := by norm_num
  have a3 : 100 ^ 14 < 2 ^ 94 := by
    calc 100 ^ 14 = (100 ^ 7) ^ 2 := by rw [← pow_mul]
      _ < (2 ^ 47) ^ 2 := Nat.pow_lt_pow_left (a1 ▸ a2) (by norm_num)
      _ = 2 ^ 94 := by rw [← pow_mul]
  have value : L = 69720375229712477164533808935312303556800 := by decide +kernel
  refine ⟨low, ⟨small, fun p k hp h => stones hp h⟩, high, ⟨a1, a2, by norm_num, a3⟩, ?_,
    by decide +kernel, value.trans (by decide +kernel), value, by rw [value]; norm_num, by norm_num⟩
  by_contra! r
  have := Nat.pow_le_pow_right (show 0 < 100 by norm_num) (show _ ≤ 14 by exact Nat.lt_succ_iff.mp r)
  have b : 2 ^ 94 ≤ 2 ^ 98 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  exact absurd ((low.trans high).trans this) (not_le.mpr (a3.trans_le b))

end Arche.Lessons.Next.N5Primes.Gaps
