import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Tactic
import Arche.Lessons.Primes.Elementary

/-! Recipes in the manner of Euclid: the largest prime divisor never is five
(`nt.spread.largest`), and the last digit three cannot be copied (`nt.spread.false-copy`). -/

namespace Arche.Lessons.Next.N5Primes.Recipe
open Finset

/-- The product `Q_k = q_1 q_2 ⋯ q_k`. -/
def Q (q : ℕ → ℕ) (k : ℕ) : ℕ := ∏ i ∈ Icc 1 k, q i

/-- The recipe with the largest prime divisor. The value `q 0` plays no part. -/
def Largest (q : ℕ → ℕ) : Prop :=
  q 1 = 2 ∧ ∀ k, 1 ≤ k → IsGreatest {p | p.Prime ∧ p ∣ Q q k + 1} (q (k + 1))

/-- The recipe with the smallest prime divisor. -/
def Smallest (q : ℕ → ℕ) : Prop :=
  q 1 = 2 ∧ ∀ k, 1 ≤ k → IsLeast {p | p.Prime ∧ p ∣ Q q k + 1} (q (k + 1))

lemma Q_one (q : ℕ → ℕ) : Q q 1 = q 1 := by simp [Q]

lemma Q_succ (q : ℕ → ℕ) (k : ℕ) : Q q (k + 1) = Q q k * q (k + 1) :=
  prod_Icc_succ_top (by omega) _

lemma dvd_Q (q : ℕ → ℕ) {j k : ℕ} (hj : 1 ≤ j) (hk : j ≤ k) : q j ∣ Q q k :=
  dvd_prod_of_mem q (mem_Icc.mpr ⟨hj, hk⟩)

/-- A rule that picks a prime divisor of each number from `2` on produces a sequence. -/
lemma exists_seq (f : ℕ → ℕ) :
    ∃ q : ℕ → ℕ, q 1 = 2 ∧ ∀ k, 1 ≤ k → q (k + 1) = f (Q q k + 1) := by
  let S : ℕ → ℕ × ℕ := fun k => Nat.rec (2, 2) (fun _ s => (f (s.2 + 1), s.2 * f (s.2 + 1))) k
  let q : ℕ → ℕ := fun k => (S (k - 1)).1
  have h : ∀ k, Q q (k + 1) = (S k).2 := by
    intro k
    induction k with
    | zero => simp [Q, q, S]
    | succ k ih => rw [Q_succ, ih]; rfl
  refine ⟨q, rfl, fun k hk => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [h]
  rfl

/-- The recipe can be carried out: there is such a sequence. -/
lemma exists_largest : ∃ q, Largest q := by
  have h : ∀ n : ℕ, ∃ p, 2 ≤ n → IsGreatest {p | p.Prime ∧ p ∣ n} p := by
    intro n
    by_cases hn : 2 ≤ n
    · have ne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hn
      refine ⟨n.primeFactors.max' ne, fun _ => ⟨?_, fun p hp => ?_⟩⟩
      · have := Nat.mem_primeFactors.mp (max'_mem _ ne)
        exact ⟨this.1, this.2.1⟩
      · exact le_max' _ _ (Nat.mem_primeFactors.mpr ⟨hp.1, hp.2, by omega⟩)
    · exact ⟨0, fun h => absurd h hn⟩
  choose f hf using h
  obtain ⟨q, h1, h2⟩ := exists_seq f
  have pos : ∀ k, 1 ≤ k → 1 ≤ Q q k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => rw [Q_one, h1]; norm_num
    | succ k hk ih =>
      rw [Q_succ, h2 k hk]
      exact Nat.mul_pos ih (hf _ (by omega)).1.1.pos
  exact ⟨q, h1, fun k hk => h2 k hk ▸ hf _ (by have := pos k hk; omega)⟩

section
variable {q : ℕ → ℕ} (h : Largest q)
include h

lemma prime {k : ℕ} (hk : 1 ≤ k) : (q k).Prime := by
  obtain rfl | ⟨m, hm, rfl⟩ : k = 1 ∨ ∃ m, 1 ≤ m ∧ k = m + 1 := by
    rcases Nat.lt_or_ge 1 k with h | h
    · exact .inr ⟨k - 1, by omega, by omega⟩
    · exact .inl (by omega)
  · rw [h.1]; exact Nat.prime_two
  · exact (h.2 m hm).1.1

/-- Step 1. A member differs from all earlier ones. -/
lemma fresh {j k : ℕ} (hj : 1 ≤ j) (hk : j ≤ k) : q (k + 1) ≠ q j := by
  intro e
  have h1 : q (k + 1) ∣ Q q k := e ▸ dvd_Q q hj hk
  have h2 : q (k + 1) ∣ Q q k + 1 := (h.2 k (hj.trans hk)).1.2
  exact (prime h (by omega)).not_dvd_one ((Nat.dvd_add_right h1).mp h2)

lemma injOn : Set.InjOn q (Set.Ici 1) := by
  have key : ∀ j k, 1 ≤ j → j < k → q k ≠ q j := by
    intro j k hj hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    exact fresh h hj (by omega)
  intro a ha b hb e
  rcases lt_trichotomy a b with l | l | l
  · exact absurd e.symm (key a b ha l)
  · exact l
  · exact absurd e (key b a hb l)

/-- Step 2. `Q_k` is twice an odd number. -/
lemma twice_odd {k : ℕ} (hk : 1 ≤ k) : ∃ m, Odd m ∧ Q q k = 2 * m := by
  induction k, hk using Nat.le_induction with
  | base => exact ⟨1, odd_one, by rw [Q_one, h.1]⟩
  | succ k hk ih =>
    obtain ⟨m, hm, e⟩ := ih
    have ne : q (k + 1) ≠ 2 := h.1 ▸ fresh h le_rfl hk
    exact ⟨m * q (k + 1), hm.mul ((prime h (by omega)).odd_of_ne_two ne), by
      rw [Q_succ, e, mul_assoc]⟩

lemma even_not_four {k : ℕ} (hk : 1 ≤ k) : 2 ∣ Q q k ∧ ¬ 4 ∣ Q q k := by
  obtain ⟨m, hm, e⟩ := twice_odd h hk
  have := Nat.odd_iff.mp hm
  omega

end

/-- The larger of two primes is the largest prime divisor of their product. -/
lemma greatest_mul {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (hab : a ≤ b) :
    IsGreatest {p | p.Prime ∧ p ∣ a * b} b := by
  refine ⟨⟨hb, dvd_mul_left b a⟩, fun p hp => ?_⟩
  rcases hp.1.dvd_mul.mp hp.2 with d | d
  · exact ((Nat.prime_dvd_prime_iff_eq hp.1 ha).mp d).le.trans hab
  · exact ((Nat.prime_dvd_prime_iff_eq hp.1 hb).mp d).le

lemma greatest_self {a : ℕ} (ha : a.Prime) : IsGreatest {p | p.Prime ∧ p ∣ a} a :=
  ⟨⟨ha, dvd_rfl⟩, fun _ hp => ((Nat.prime_dvd_prime_iff_eq hp.1 ha).mp hp.2).le⟩

/-- The first six members. -/
lemma members {q : ℕ → ℕ} (h : Largest q) :
    q 1 = 2 ∧ q 2 = 3 ∧ q 3 = 7 ∧ q 4 = 43 ∧ q 5 = 139 ∧ q 6 = 50207 ∧
      Q q 4 + 1 = 1807 := by
  have h1 := h.1
  have h2 : q 2 = 3 := (h.2 1 le_rfl).unique <| by
    rw [Q_one, h1]; exact greatest_self (by norm_num)
  have e2 : Q q 2 = 6 := by rw [Q_succ, Q_one, h1, h2]
  have h3 : q 3 = 7 := (h.2 2 (by norm_num)).unique <| by
    rw [e2]; exact greatest_self (by norm_num)
  have e3 : Q q 3 = 42 := by rw [Q_succ, e2, h3]
  have h4 : q 4 = 43 := (h.2 3 (by norm_num)).unique <| by
    rw [e3]; exact greatest_self (by norm_num)
  have e4 : Q q 4 = 1806 := by rw [Q_succ, e3, h4]
  have h5 : q 5 = 139 := (h.2 4 (by norm_num)).unique <| by
    rw [e4, show 1806 + 1 = 13 * 139 by norm_num]
    exact greatest_mul (by norm_num) (by norm_num) (by norm_num)
  have e5 : Q q 5 = 251034 := by rw [Q_succ, e4, h5]
  have h6 : q 6 = 50207 := (h.2 5 (by norm_num)).unique <| by
    rw [e5, show 251034 + 1 = 5 * 50207 by norm_num]
    exact greatest_mul (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h1, h2, h3, h4, h5, h6, by rw [e4]⟩

/-- Step 3. Five is not a member. -/
lemma ne_five {q : ℕ → ℕ} (h : Largest q) {k : ℕ} (hk : 1 ≤ k) : q k ≠ 5 := by
  obtain ⟨h1, h2, h3, -⟩ := members h
  intro e
  -- the first three members are `2`, `3`, `7`
  obtain ⟨m, hm, rfl⟩ : ∃ m, 3 ≤ m ∧ k = m + 1 := by
    by_cases l : 4 ≤ k
    · exact ⟨k - 1, by omega, by omega⟩
    · interval_cases k <;> omega
  have g := h.2 m (by omega)
  rw [e] at g
  have d2 : 2 ∣ Q q m := h1 ▸ dvd_Q q le_rfl (by omega)
  have d3 : 3 ∣ Q q m := h2 ▸ dvd_Q q (by norm_num) (by omega)
  -- `5` is the only prime divisor
  have only : ∀ {d : ℕ}, d.Prime → d ∣ Q q m + 1 → d = 5 := by
    intro d hd hdv
    have le : d ≤ 5 := g.2 ⟨hd, hdv⟩
    have := hd.two_le
    interval_cases d
    · omega
    · omega
    · exact absurd hd (by norm_num)
    · rfl
  have pow := Nat.eq_prime_pow_of_unique_prime_dvd (Nat.succ_ne_zero _) only
  set a := (Q q m + 1).primeFactorsList.length
  -- `5 ^ a - 1` is divisible by `4`
  have four : 5 ^ a % 4 = 1 := by simp [Nat.pow_mod]
  refine (even_not_four h (show 1 ≤ m by omega)).2 ?_
  omega

/-- The smallest prime divisor, read off from the primes below it. -/
lemma least_of {n a : ℕ} (ha : a.Prime) (hd : a ∣ n)
    (hs : ∀ p ∈ Finset.range a, p.Prime → ¬ p ∣ n) : IsLeast {p | p.Prime ∧ p ∣ n} a :=
  ⟨⟨ha, hd⟩, fun p hp => by
    by_contra! l
    exact hs p (Finset.mem_range.mpr l) hp.1 hp.2⟩

/-- The remark: the first seven members of the recipe with the smallest prime divisor. -/
lemma members_smallest {q : ℕ → ℕ} (h : Smallest q) :
    q 1 = 2 ∧ q 2 = 3 ∧ q 3 = 7 ∧ q 4 = 43 ∧ q 5 = 13 ∧ q 6 = 53 ∧ q 7 = 5 := by
  have h1 := h.1
  have h2 : q 2 = 3 := (h.2 1 le_rfl).unique <| by
    rw [Q_one, h1]; exact least_of (by norm_num) (by norm_num) (by decide)
  have e2 : Q q 2 = 6 := by rw [Q_succ, Q_one, h1, h2]
  have h3 : q 3 = 7 := (h.2 2 (by norm_num)).unique <| by
    rw [e2]; exact least_of (by norm_num) (by norm_num) (by decide)
  have e3 : Q q 3 = 42 := by rw [Q_succ, e2, h3]
  have h4 : q 4 = 43 := (h.2 3 (by norm_num)).unique <| by
    rw [e3]; exact least_of (by norm_num) (by norm_num) (by decide +kernel)
  have e4 : Q q 4 = 1806 := by rw [Q_succ, e3, h4]
  have h5 : q 5 = 13 := (h.2 4 (by norm_num)).unique <| by
    rw [e4]; exact least_of (by norm_num) (by norm_num) (by decide +kernel)
  have e5 : Q q 5 = 23478 := by rw [Q_succ, e4, h5]
  have h6 : q 6 = 53 := (h.2 5 (by norm_num)).unique <| by
    rw [e5]; exact least_of (by norm_num) (by norm_num) (by decide +kernel)
  have e6 : Q q 6 = 1244334 := by rw [Q_succ, e5, h6]
  have h7 : q 7 = 5 := (h.2 6 (by norm_num)).unique <| by
    rw [e6]; exact least_of (by norm_num) (by norm_num) (by decide +kernel)
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- nt.spread.largest.proof. The recipe with the largest prime divisor gives a sequence of
different primes without `5`. The members named in the statement and in the remark are included. -/
theorem largest :
    (∃ q, Largest q) ∧
    (∀ q, Largest q →
      (∀ k, 1 ≤ k → (q k).Prime) ∧ Set.InjOn q (Set.Ici 1) ∧ (∀ k, 1 ≤ k → q k ≠ 5) ∧
      (q 1 = 2 ∧ q 2 = 3 ∧ q 3 = 7 ∧ q 4 = 43 ∧ q 5 = 139 ∧ q 6 = 50207) ∧
      Q q 4 + 1 = 1807 ∧ 1807 = 13 * 139) ∧
    ∀ q, Smallest q →
      q 1 = 2 ∧ q 2 = 3 ∧ q 3 = 7 ∧ q 4 = 43 ∧ q 5 = 13 ∧ q 6 = 53 ∧ q 7 = 5 := by
  refine ⟨exists_largest, fun q h => ?_, fun q h => members_smallest h⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, e⟩ := members h
  exact ⟨fun k hk => prime h hk, injOn h, fun k hk => ne_five h hk,
    ⟨h1, h2, h3, h4, h5, h6⟩, e, by norm_num⟩

/-! ### The last digit three -/

/-- The endings `1` and `9` stay among themselves. -/
lemma one_nine {a b : ℕ} (ha : a % 10 = 1 ∨ a % 10 = 9) (hb : b % 10 = 1 ∨ b % 10 = 9) :
    a * b % 10 = 1 ∨ a * b % 10 = 9 := by
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [Nat.mul_mod, ha, hb]

/-- A number that ends in `3` has a prime divisor that ends in `3` or in `7`. -/
lemma three_or_seven {N : ℕ} (hN : N % 10 = 3) :
    ∃ p, p.Prime ∧ p ∣ N ∧ (p % 10 = 3 ∨ p % 10 = 7) := by
  by_contra! none
  have ends : ∀ p ∈ N.primeFactorsList, p % 10 = 1 ∨ p % 10 = 9 := by
    intro p hp
    have pp := Nat.prime_of_mem_primeFactorsList hp
    have dv := Nat.dvd_of_mem_primeFactorsList hp
    have := none p pp dv
    have h2 : ¬ 2 ∣ p := fun h => by have := h.trans dv; omega
    have h5 : ¬ 5 ∣ p := fun h => by have := h.trans dv; omega
    omega
  have prod : ∀ l : List ℕ, (∀ p ∈ l, p % 10 = 1 ∨ p % 10 = 9) →
      l.prod % 10 = 1 ∨ l.prod % 10 = 9 := by
    intro l hl
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.prod_cons]
      exact one_nine (hl a (by simp)) (ih fun p hp => hl p (by simp [hp]))
  have := prod _ ends
  rw [Nat.prod_primeFactorsList (by omega)] at this
  omega

/-- nt.spread.false-copy.witness. The claim fails for `Q = 13`; the remainder `1` modulo `4` is
closed under products, the endings other than `3` are not; and what is true instead. -/
theorem falseCopy :
    (¬ ∀ Q : ℕ, (∃ l : List ℕ, l ≠ [] ∧ (∀ p ∈ l, p.Prime ∧ p % 10 = 3) ∧ Q = l.prod) →
      ∃ p, p.Prime ∧ p ∣ 10 * Q + 3 ∧ p % 10 = 3) ∧
    (Nat.Prime 13 ∧ 13 % 10 = 3 ∧ 10 * 13 + 3 = 133 ∧ 133 = 7 * 19 ∧
      (∀ p : ℕ, p.Prime ∧ p ∣ 133 ↔ p = 7 ∨ p = 19) ∧ 7 % 10 = 7 ∧ 19 % 10 = 9) ∧
    ((∀ a b : ℕ, a % 4 = 1 → b % 4 = 1 → a * b % 4 = 1) ∧
      (∀ l : List ℕ, (∀ a ∈ l, a % 4 = 1) → l.prod % 4 ≠ 3) ∧
      7 * 9 = 63 ∧ 63 % 10 = 3) ∧
    (∀ N : ℕ, N % 10 = 3 → ∃ p, p.Prime ∧ p ∣ N ∧ (p % 10 = 3 ∨ p % 10 = 7)) ∧
    ∀ a b : ℕ, (a % 10 = 1 ∨ a % 10 = 9) → (b % 10 = 1 ∨ b % 10 = 9) →
      a * b % 10 = 1 ∨ a * b % 10 = 9 := by
  have only : ∀ p : ℕ, p.Prime ∧ p ∣ 133 ↔ p = 7 ∨ p = 19 := by
    intro p
    constructor
    · rintro ⟨hp, hd⟩
      rw [show 133 = 7 * 19 by norm_num, hp.dvd_mul, Nat.prime_dvd_prime_iff_eq hp (by norm_num),
        Nat.prime_dvd_prime_iff_eq hp (by norm_num)] at hd
      exact hd
    · rintro (rfl | rfl) <;> norm_num
  have mul4 : ∀ a b : ℕ, a % 4 = 1 → b % 4 = 1 → a * b % 4 = 1 := by
    intro a b ha hb
    simp [Nat.mul_mod, ha, hb]
  refine ⟨fun claim => ?_, ⟨by norm_num, by norm_num, by norm_num, by norm_num, only,
    by norm_num, by norm_num⟩, ⟨mul4, fun l hl => ?_, by norm_num, by norm_num⟩,
    fun N => three_or_seven, fun a b => one_nine⟩
  · obtain ⟨p, hp, hd, h3⟩ := claim 13 ⟨[13], by simp, by simp; norm_num, by simp⟩
    rcases (only p).mp ⟨hp, hd⟩ with rfl | rfl <;> omega
  · have : l.prod % 4 = 1 := by
      induction l with
      | nil => simp
      | cons a l ih =>
        rw [List.prod_cons]
        exact mul4 _ _ (hl a (by simp)) (ih fun p hp => hl p (by simp [hp]))
    omega

end Arche.Lessons.Next.N5Primes.Recipe
