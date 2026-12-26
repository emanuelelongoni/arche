import Mathlib.Algebra.Ring.GeomSum
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
Certificates for the treatise "The primes", third part: how many primes there are up to thirty, up
to a thousand and up to ten million. The sieve of Eratosthenes runs on one large number whose binary
digits are the marks. Its correctness is proved, and Lean's kernel carries out the arithmetic.
-/

namespace Arche.Developments.Treatises.Primes3

open Finset

/-- The number with the binary digit `1` at the places `0, w, 2w, …, (m-1)w`. -/
def comb (w m : ℕ) : ℕ := (2 ^ (w * m) - 1) / (2 ^ w - 1)

/-- The digits `1` of `x` at the places below `24 * m`, counted by the class of the place modulo
`24`: after masking, each class is a number in base `2 ^ 24` with digits `0` and `1`, and the sum of
the digits is the remainder on division by `2 ^ 24 - 1`. -/
def ones (x m : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => ones x m i + ((x >>> i) &&& comb 24 m) % (2 ^ 24 - 1)

/-- The marks: for each `p` in the list the places `2p, 3p, …` up to `N`. -/
def marks (N : ℕ) : List ℕ → ℕ
  | [] => 0
  | p :: l => marks N l ||| (comb p (N / p - 1) <<< (2 * p))

/-- The numbers from `2` to `K` that no smaller number from `2` to `56` divides. All primes up to
`K` are among them. -/
def small (K : ℕ) : List ℕ :=
  (List.range' 2 (K - 1)).filter fun k => (List.range' 2 55).all fun d => k % d != 0 || k == d

lemma comb_eq {w : ℕ} (hw : 0 < w) (m : ℕ) : comb w m = ∑ k ∈ range m, 2 ^ (w * k) := by
  have h : 2 ≤ 2 ^ w := Nat.le_self_pow hw.ne' 2
  rw [comb, pow_mul, ← Nat.geomSum_eq h]
  exact sum_congr rfl fun k _ => (pow_mul 2 w k).symm

lemma comb_lt {w : ℕ} (hw : 0 < w) (m : ℕ) : comb w m < 2 ^ (w * m) := by
  have h : 2 ≤ 2 ^ w := Nat.le_self_pow hw.ne' 2
  have : (2 ^ (w * m) - 1) / (2 ^ w - 1) ≤ 2 ^ (w * m) - 1 := Nat.div_le_self _ _
  have := Nat.two_pow_pos (w * m)
  unfold comb; omega

lemma comb_succ {w : ℕ} (hw : 0 < w) (m : ℕ) : comb w (m + 1) = 2 ^ (w * m) ||| comb w m := by
  have := Nat.two_pow_add_eq_or_of_lt (comb_lt hw m) 1
  rw [mul_one] at this
  rw [← this, comb_eq hw, sum_range_succ, ← comb_eq hw, add_comm]

lemma testBit_comb {w : ℕ} (hw : 0 < w) (m n : ℕ) :
    (comb w m).testBit n = true ↔ w ∣ n ∧ n < w * m := by
  induction m with
  | zero => simp [comb_eq hw]
  | succ m ih =>
    rw [comb_succ hw, Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_two_pow, decide_eq_true_eq]
    constructor
    · rintro (rfl | ⟨a, b⟩)
      · exact ⟨dvd_mul_right _ _, by rw [mul_add]; omega⟩
      · exact ⟨a, by rw [mul_add]; omega⟩
    · rintro ⟨⟨k, rfl⟩, b⟩
      have : k < m + 1 := lt_of_mul_lt_mul_left b hw.le
      rcases Nat.lt_succ_iff_lt_or_eq.mp this with h | rfl
      · exact .inr ⟨dvd_mul_right _ _, Nat.mul_lt_mul_of_pos_left h hw⟩
      · exact .inl rfl

lemma and_two_pow (x i : ℕ) : x &&& 2 ^ i = 2 ^ i * (x.testBit i).toNat := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [Nat.testBit_and, Nat.testBit_two_pow]
  by_cases h : i = j
  · subst h; cases x.testBit i <;> simp
  · cases x.testBit i <;> simp [h]

lemma and_comb {w : ℕ} (hw : 0 < w) (x m : ℕ) :
    x &&& comb w m = ∑ j ∈ range m, (x.testBit (w * j)).toNat * 2 ^ (w * j) := by
  induction m with
  | zero => simp [comb_eq hw]
  | succ m ih =>
    have a : x &&& comb w m < 2 ^ (w * m) := Nat.and_le_right.trans_lt (comb_lt hw m)
    rw [comb_succ hw, Nat.and_or_distrib_left, and_two_pow,
      ← Nat.two_pow_add_eq_or_of_lt a, sum_range_succ, ih]
    ring

lemma digits {m : ℕ} (hm : m < 2 ^ 24 - 1) (x : ℕ) :
    (x &&& comb 24 m) % (2 ^ 24 - 1) = ∑ j ∈ range m, (x.testBit (24 * j)).toNat := by
  rw [and_comb (by norm_num)]
  have e : (∑ j ∈ range m, (x.testBit (24 * j)).toNat * 2 ^ (24 * j)) ≡
      ∑ j ∈ range m, (x.testBit (24 * j)).toNat [MOD 2 ^ 24 - 1] := by
    rw [Nat.ModEq, sum_nat_mod, sum_nat_mod _ _ fun j => (x.testBit (24 * j)).toNat]
    refine congrArg (· % _) (sum_congr rfl fun j _ => ?_)
    have : 2 ^ 24 ≡ 1 [MOD 2 ^ 24 - 1] := by decide
    have := (this.pow j).mul_left (x.testBit (24 * j)).toNat
    rwa [one_pow, mul_one, ← pow_mul] at this
  have b : ∑ j ∈ range m, (x.testBit (24 * j)).toNat ≤ m := by
    simpa using sum_le_card_nsmul (range m) (fun j => (x.testBit (24 * j)).toNat) 1
      fun j _ => Bool.toNat_le _
  rw [e, Nat.mod_eq_of_lt (b.trans_lt hm)]

lemma ones_eq {m : ℕ} (hm : m < 2 ^ 24 - 1) (x i : ℕ) :
    ones x m i = ∑ k ∈ range i, ∑ j ∈ range m, (x.testBit (24 * j + k)).toNat := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [ones, ih, digits hm, sum_range_succ]
    simp [Nat.testBit_shiftRight, add_comm]

lemma sum_blocks (f : ℕ → ℕ) (w m : ℕ) :
    ∑ n ∈ range (w * m), f n = ∑ j ∈ range m, ∑ k ∈ range w, f (w * j + k) := by
  induction m with
  | zero => simp
  | succ m ih => rw [mul_add, mul_one, sum_range_add, ih, sum_range_succ _ m]

/-- The count of the digits is right. -/
lemma ones_card {m : ℕ} (hm : m < 2 ^ 24 - 1) (x : ℕ) :
    ones x m 24 = #{n ∈ range (24 * m) | x.testBit n = true} := by
  rw [ones_eq hm, sum_comm, ← sum_blocks fun n => (x.testBit n).toNat,
    card_filter]
  exact sum_congr rfl fun n _ => by cases x.testBit n <;> rfl

lemma testBit_marks {N : ℕ} {l : List ℕ} (hl : ∀ p ∈ l, 2 ≤ p) (n : ℕ) :
    (marks N l).testBit n = true ↔ n ≤ N ∧ ∃ p ∈ l, p ∣ n ∧ 2 * p ≤ n := by
  induction l with
  | nil => simp [marks]
  | cons p l ih =>
    have p2 : 2 ≤ p := hl p (by simp)
    have p0 : 0 < p := by omega
    have one : (comb p (N / p - 1) <<< (2 * p)).testBit n = true ↔ n ≤ N ∧ p ∣ n ∧ 2 * p ≤ n := by
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, testBit_comb p0]
      constructor
      · rintro ⟨a, ⟨k, hk⟩, c⟩
        have e : n = p * (k + 2) := by rw [mul_add]; omega
        rw [hk] at c
        have : k < N / p - 1 := lt_of_mul_lt_mul_left c p0.le
        have b : k + 2 ≤ N / p := by omega
        exact ⟨by rw [e, mul_comm]; exact (Nat.le_div_iff_mul_le p0).mp b, ⟨_, e⟩, a⟩
      · rintro ⟨a, ⟨k, rfl⟩, c⟩
        have k2 : 2 ≤ k := by rw [mul_comm] at c; exact le_of_mul_le_mul_left c p0
        have b : k ≤ N / p := (Nat.le_div_iff_mul_le p0).mpr (by rwa [mul_comm])
        have e : p * k - 2 * p = p * (k - 2) := by rw [Nat.mul_sub, mul_comm 2]
        exact ⟨c, e ▸ dvd_mul_right _ _, by
          rw [e]; exact Nat.mul_lt_mul_of_pos_left (by omega) p0⟩
    rw [marks, Nat.testBit_or, Bool.or_eq_true, ih fun q hq => hl q (by simp [hq]), one]
    simp only [List.mem_cons, exists_eq_or_imp]
    rw [and_or_left, or_comm]

lemma small_ge {K k : ℕ} (h : k ∈ small K) : 2 ≤ k := by
  simp only [small, List.mem_filter, List.mem_range'_1] at h; omega

lemma mem_small {K p : ℕ} (hp : p.Prime) (h : p ≤ K) : p ∈ small K := by
  have := hp.two_le
  simp only [small, List.mem_filter, List.mem_range'_1, List.all_eq_true, Bool.or_eq_true,
    bne_iff_ne, beq_iff_eq]
  refine ⟨by omega, fun d hd => ?_⟩
  by_cases e : p % d = 0
  · exact .inr ((hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero e)).resolve_left (by omega)).symm
  · exact .inl e

/-- The sieve counts the primes. -/
theorem sieve {N K m : ℕ} (hN : 1 ≤ N) (hK : N < (K + 1) ^ 2) (h : N < 24 * m)
    (hm : m < 2 ^ 24 - 1) : Nat.primeCounting N = N - 1 - ones (marks N (small K)) m 24 := by
  have comp : {n ∈ range (24 * m) | (marks N (small K)).testBit n = true} =
      {n ∈ Icc 2 N | ¬ n.Prime} := by
    ext n
    simp only [mem_filter, mem_range, mem_Icc, testBit_marks fun p => small_ge]
    constructor
    · rintro ⟨-, a, p, hp, d, c⟩
      have := small_ge hp
      refine ⟨⟨by omega, a⟩, fun q => ?_⟩
      rcases q.eq_one_or_self_of_dvd p d with e | e <;> omega
    · rintro ⟨⟨a, b⟩, c⟩
      refine ⟨by omega, b, n.minFac, ?_, n.minFac_dvd, ?_⟩
      · refine mem_small (Nat.minFac_prime (by omega)) ?_
        have := Nat.minFac_sq_le_self (by omega) c
        exact Nat.lt_succ_iff.mp (lt_of_pow_lt_pow_left₀ 2 (by omega) (this.trans_lt (b.trans_lt hK)))
      · obtain ⟨k, hk⟩ := n.minFac_dvd
        have k2 : 2 ≤ k := by
          rcases k with _ | _ | k
          · omega
          · exact absurd (Nat.minFac_prime (by omega : n ≠ 1)) (by rwa [← (by omega : n = n.minFac)])
          · omega
        calc 2 * n.minFac ≤ k * n.minFac := Nat.mul_le_mul_right _ k2
          _ = n := by rw [mul_comm]; exact hk.symm
  have prim : Nat.primeCounting N = #{n ∈ Icc 2 N | n.Prime} := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    congr 1; ext n
    simp only [mem_filter, mem_range, mem_Icc]
    exact ⟨fun ⟨a, b⟩ => ⟨⟨b.two_le, by omega⟩, b⟩, fun ⟨a, b⟩ => ⟨by omega, b⟩⟩
  have total := card_filter_add_card_filter_not (s := Icc 2 N) (fun n => n.Prime)
  rw [Nat.card_Icc] at total
  rw [ones_card hm, comp, prim]
  omega

set_option maxRecDepth 100000 in
/-- "The rule promises 664,918 primes, and there are 664,579": there are exactly `664579` primes up
to ten million. -/
theorem ten_million : Nat.primeCounting 10000000 = 664579 := by
  rw [sieve (K := 3162) (m := 416667) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  decide +kernel

/-- There are `10` primes up to thirty and `168` up to a thousand. -/
theorem thirty_and_thousand : Nat.primeCounting 30 = 10 ∧ Nat.primeCounting 1000 = 168 := by
  constructor
  · rw [sieve (K := 5) (m := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    decide +kernel
  · rw [sieve (K := 31) (m := 42) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    decide +kernel

end Arche.Developments.Treatises.Primes3
