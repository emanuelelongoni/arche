import Arche.Lessons.First.W9Counting.Table
import Mathlib.NumberTheory.Divisors

/-!
The numbers of divisors of `1, …, n`, added up by the divisors, and their average.
-/

namespace Arche.Lessons.First.W9Counting.Divisors

open Finset

/-- `H_n = 1 + 1/2 + ⋯ + 1/n`. -/
def H (n : ℕ) : ℚ := ∑ j ∈ Icc 1 n, (1 : ℚ) / j

/-- The pairs `(j, k)` of numbers from `1` to `n` such that `j` divides `k`. -/
def pairs (n : ℕ) : Finset (ℕ × ℕ) := {p ∈ Icc 1 n ×ˢ Icc 1 n | p.1 ∣ p.2}

/-- The multiples of `j` from `1` to `n` are `j, 2j, 3j, …`, and there are `⌊n/j⌋` of them. -/
lemma card_multiples (n : ℕ) {j : ℕ} (hj : 0 < j) : #{k ∈ Icc 1 n | j ∣ k} = n / j := by
  have list : {k ∈ Icc 1 n | j ∣ k} = (Icc 1 (n / j)).image (j * ·) := by
    ext k
    simp only [mem_filter, mem_Icc, mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, i, rfl⟩
      exact ⟨i, ⟨Nat.pos_of_mul_pos_left h1, (Nat.le_div_iff_mul_le hj).mpr (by linarith)⟩, rfl⟩
    · rintro ⟨i, ⟨h1, h2⟩, rfl⟩
      have := (Nat.le_div_iff_mul_le hj).mp h2
      exact ⟨⟨Nat.mul_pos hj h1, by linarith⟩, i, rfl⟩
  rw [list, card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left hj h), Nat.card_Icc,
    Nat.add_sub_cancel]

/-- For given `k` there are `d(k)` pairs. -/
lemma col_pairs {n k : ℕ} (hk : k ∈ Icc 1 n) :
    Table.col (Icc 1 n) (pairs n) k = #k.divisors := by
  rw [Table.col]
  congr 1
  ext j
  have hk' := mem_Icc.mp hk
  simp only [pairs, mem_filter, mem_product, Nat.mem_divisors]
  constructor
  · rintro ⟨-, -, h⟩
    exact ⟨h, by omega⟩
  · rintro ⟨h, h0⟩
    have hj : j ∈ Icc 1 n :=
      mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos h hk'.1, (Nat.le_of_dvd hk'.1 h).trans hk'.2⟩
    exact ⟨hj, ⟨hj, hk⟩, h⟩

/-- For given `j` there are `⌊n/j⌋` pairs. -/
lemma row_pairs {n j : ℕ} (hj : j ∈ Icc 1 n) :
    Table.row (Icc 1 n) (pairs n) j = n / j := by
  rw [Table.row, ← card_multiples n (mem_Icc.mp hj).1]
  congr 1
  ext k
  simp only [pairs, mem_filter, mem_product]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, ⟨hj, h.1⟩, h.2⟩⟩

/-- Step 1: the pairs are counted by `k` and by `j`. -/
lemma sum_divisors (n : ℕ) : ∑ k ∈ Icc 1 n, #k.divisors = ∑ j ∈ Icc 1 n, n / j := by
  obtain ⟨rows, cols⟩ := (Table.doubleCount (R := pairs n) (filter_subset _ _)).1
  rw [← sum_congr rfl fun k hk => col_pairs hk, ← cols, ← rows]
  exact sum_congr rfl fun j hj => row_pairs hj

/-- The ten terms with `j ≤ 10`. -/
lemma small_terms : ∑ j ∈ Icc 1 10, 100 / j = 291 := by
  have : ∑ j ∈ Icc 1 10, 100 / j = 100 + 50 + 33 + 25 + 20 + 16 + 14 + 12 + 11 + 10 := by
    simp [sum_Icc_succ_top]
  rw [this]

/-- For `1 ≤ q ≤ 9` the number of `j > 10` with `⌊100/j⌋ ≥ q` is `⌊100/q⌋ - 10`. -/
lemma card_level {q : ℕ} (hq : q ∈ Icc 1 9) :
    #{j ∈ Ioc 10 100 | q ≤ 100 / j} = 100 / q - 10 := by
  have hq' := mem_Icc.mp hq
  have : {j ∈ Ioc 10 100 | q ≤ 100 / j} = Ioc 10 (100 / q) := by
    ext j
    simp only [mem_filter, mem_Ioc]
    constructor
    · rintro ⟨⟨h1, -⟩, h⟩
      refine ⟨h1, (Nat.le_div_iff_mul_le (by omega)).mpr ?_⟩
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le (by omega)).mp h
    · rintro ⟨h1, h⟩
      refine ⟨⟨h1, h.trans (Nat.div_le_self _ _)⟩, (Nat.le_div_iff_mul_le (by omega)).mpr ?_⟩
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le (by omega)).mp h
  rw [this, Nat.card_Ioc]

/-- The terms with `j > 10`, counted by their value. -/
lemma large_terms : ∑ j ∈ Ioc 10 100, 100 / j = 191 := by
  have value : ∀ j ∈ Ioc 10 100, 100 / j = #{q ∈ Icc 1 9 | q ≤ 100 / j} := by
    intro j hj
    have hj' := mem_Ioc.mp hj
    have top : 100 / j ≤ 9 := Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega))
    have : {q ∈ Icc 1 9 | q ≤ 100 / j} = Icc 1 (100 / j) := by
      ext q
      simp only [mem_filter, mem_Icc]
      omega
    rw [this, Nat.card_Icc, Nat.add_sub_cancel]
  calc ∑ j ∈ Ioc 10 100, 100 / j
      = ∑ j ∈ Ioc 10 100, #{q ∈ Icc 1 9 | q ≤ 100 / j} := sum_congr rfl value
    _ = ∑ q ∈ Icc 1 9, #{j ∈ Ioc 10 100 | q ≤ 100 / j} := by
        simp only [card_filter]
        exact sum_comm
    _ = ∑ q ∈ Icc 1 9, (100 / q - 10) := sum_congr rfl fun q hq => card_level hq
    _ = 90 + 40 + 23 + 15 + 10 + 6 + 4 + 2 + 1 := by simp [sum_Icc_succ_top]
    _ = 191 := rfl

/-- Step 2, one term: `n/j - 1 < ⌊n/j⌋ ≤ n/j`. -/
lemma bracket (n : ℕ) {j : ℕ} (hj : 0 < j) :
    (n : ℚ) / j - 1 < (n / j : ℕ) ∧ ((n / j : ℕ) : ℚ) ≤ (n : ℚ) / j := by
  have hj' : (0 : ℚ) < j := by exact_mod_cast hj
  constructor
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hj']
    have := Nat.lt_mul_div_succ n hj
    have : (n : ℚ) < j * ((n / j : ℕ) + 1) := by exact_mod_cast this
    linarith
  · rw [le_div_iff₀ hj']
    exact_mod_cast Nat.div_mul_le_self n j

/-- `x.comb.tally.divisors.solution`. The sum of the numbers of divisors is the sum of the rounded
quotients, for every `n`; it is `482` for `n = 100`; and for `n ≥ 1` the average is greater than
`H_n - 1` and at most `H_n`. -/
theorem divisors :
    (∀ n : ℕ, ∑ k ∈ Icc 1 n, #k.divisors = ∑ j ∈ Icc 1 n, n / j) ∧
    ∑ k ∈ Icc 1 100, #k.divisors = 482 ∧
    ∀ n : ℕ, 1 ≤ n →
      H n - 1 < (∑ k ∈ Icc 1 n, (#k.divisors : ℚ)) / n ∧
      (∑ k ∈ Icc 1 n, (#k.divisors : ℚ)) / n ≤ H n := by
  refine ⟨sum_divisors, ?_, ?_⟩
  · have split : Icc 1 100 = Icc 1 10 ∪ Ioc 10 100 := by
      ext j
      simp only [mem_union, mem_Icc, mem_Ioc]
      omega
    have apart : Disjoint (Icc 1 10) (Ioc 10 100) := by
      rw [disjoint_left]
      intro j h h'
      have := mem_Icc.mp h
      have := mem_Ioc.mp h'
      omega
    rw [sum_divisors, split, sum_union apart, small_terms, large_terms]
  · intro n hn
    have n0 : (0 : ℚ) < n := by exact_mod_cast hn
    have cast : ∑ k ∈ Icc 1 n, (#k.divisors : ℚ) = ∑ j ∈ Icc 1 n, ((n / j : ℕ) : ℚ) := by
      exact_mod_cast sum_divisors n
    have nH : ∑ j ∈ Icc 1 n, (n : ℚ) / j = n * H n := by
      rw [H, mul_sum]
      exact sum_congr rfl fun j _ => by rw [mul_one_div]
    have lower : n * H n - n < ∑ j ∈ Icc 1 n, ((n / j : ℕ) : ℚ) := by
      calc n * H n - n = ∑ j ∈ Icc 1 n, ((n : ℚ) / j - 1) := by
            rw [sum_sub_distrib, nH]
            simp
        _ < _ := sum_lt_sum_of_nonempty ⟨1, mem_Icc.mpr ⟨le_rfl, hn⟩⟩
            fun j hj => (bracket n (mem_Icc.mp hj).1).1
    have upper : ∑ j ∈ Icc 1 n, ((n / j : ℕ) : ℚ) ≤ n * H n := by
      rw [← nH]
      exact sum_le_sum fun j hj => (bracket n (mem_Icc.mp hj).1).2
    rw [cast, lt_div_iff₀ n0, div_le_iff₀ n0]
    constructor <;> linarith

end Arche.Lessons.First.W9Counting.Divisors
