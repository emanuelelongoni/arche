import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Nat.Find
import Mathlib.Tactic

/-! Growing blocks of two colours. -/

namespace Arche.Lessons.Next.N14Return.NoEndlessRow

/-- The number of the integers in the first `k` blocks: `1 + 2 + ⋯ + k`. -/
def upTo : ℕ → ℕ
  | 0 => 0
  | k+1 => upTo k + (k+1)

lemma upTo_mono : Monotone upTo := monotone_nat_of_le_succ fun k => by simp [upTo]

lemma le_upTo (k : ℕ) : k ≤ upTo k := by
  cases k with
  | zero => exact le_rfl
  | succ k => simp [upTo]

lemma reached (n : ℕ) : ∃ k, n ≤ upTo k := ⟨n, le_upTo n⟩

/-- The number of the block that contains `n ≥ 1`. -/
def blockOf (n : ℕ) : ℕ := Nat.find (reached n)

/-- Block `k + 1` consists of the `k + 1` numbers after the first `k` blocks. -/
lemma blockOf_eq {k i : ℕ} (hi : i ≤ k) : blockOf (upTo k + 1 + i) = k+1 := by
  rw [blockOf, Nat.find_eq_iff]
  refine ⟨by simp only [upTo]; omega, fun l hl => ?_⟩
  have := upTo_mono (show l ≤ k by omega)
  omega

/-- The colour: `true` is red and `false` is blue. Blocks with an odd number of members are red. -/
def colour (n : ℕ) : Bool := decide (Odd (blockOf n))

/-- Step 1, the row meets a block. If block `k + 1` begins after `a` and has at least `d` members, then
the row `a, a+d, …` has a member in it. -/
lemma meets {a d k : ℕ} (hd : 1 ≤ d) (ha : a ≤ upTo k) (hk : d ≤ k+1) :
    ∃ t, ∃ i ≤ k, a+t*d = upTo k + 1 + i := by
  have ex : ∃ t, upTo k < a+t*d :=
    ⟨upTo k+1, by nlinarith⟩
  classical
  -- the first member of the row after the first `k` blocks
  let t := Nat.find ex
  have h1 : upTo k < a+t*d := Nat.find_spec ex
  have ne : t ≠ 0 := by intro z; rw [z] at h1; omega
  obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero ne
  have h2 : a+s*d ≤ upTo k := not_lt.mp (Nat.find_min ex (show s < t by omega))
  have e : a+t*d = a+s*d+d := by rw [hs, Nat.succ_eq_add_one]; ring
  exact ⟨t, a+t*d-(upTo k+1), by omega, by omega⟩

/-- `x.ana.recurrence.no-endless-row.solution`. There is a colouring of the positive integers in which
one number is red, the next two are blue, the next three are red, and so on: the block with `k` numbers
is `s_k + 1, …, s_k + k`, where `s_k = k (k - 1) / 2`, and it is red (`true`) exactly for odd `k`. These
blocks contain every positive integer. In every infinite row `a, a + d, a + 2 d, …` both colours occur,
so that no such row has one colour. The block with `k` numbers is a row of `k` numbers with the
difference `1` and with one colour. -/
theorem noEndlessRow : ∃ (c : ℕ → Bool) (s : ℕ → ℕ),
    (∀ k, s k = k*(k-1)/2) ∧
    (∀ n ≥ 1, ∃ k ≥ 1, ∃ i ∈ Finset.Icc 1 k, n = s k + i) ∧
    (∀ k ≥ 1, ∀ i ∈ Finset.Icc 1 k, c (s k + i) = decide (Odd k)) ∧
    (∀ a ≥ 1, ∀ d ≥ 1, (∃ t, c (a+t*d) = true) ∧ ∃ t, c (a+t*d) = false) ∧
    (¬ ∃ a ≥ 1, ∃ d ≥ 1, ∃ e, ∀ t, c (a+t*d) = e) ∧
    ∀ k ≥ 1, ∃ a ≥ 1, ∃ e, ∀ t < k, c (a+t*1) = e := by
  have col {k i : ℕ} (hi : i ≤ k) : colour (upTo k + 1 + i) = decide (Odd (k+1)) := by
    rw [colour, blockOf_eq hi]
  have both : ∀ a ≥ 1, ∀ d ≥ 1, (∃ t, colour (a+t*d) = true) ∧ ∃ t, colour (a+t*d) = false := by
    intro a _ d hd
    -- beyond `a` there are a red and a blue block of at least `d` members
    have reach (k : ℕ) (hk : a+d ≤ k) : ∃ t, colour (a+t*d) = decide (Odd (k+1)) := by
      obtain ⟨t, i, hi, e⟩ := meets hd (show a ≤ upTo k from by have := le_upTo k; omega)
        (show d ≤ k+1 by omega)
      exact ⟨t, by rw [e, col hi]⟩
    obtain ⟨t, ht⟩ := reach (2*(a+d)) (by omega)
    obtain ⟨u, hu⟩ := reach (2*(a+d)+1) (by omega)
    refine ⟨⟨t, ht.trans (decide_eq_true ⟨a+d, rfl⟩)⟩, u, hu.trans (decide_eq_false ?_)⟩
    rw [Nat.not_odd_iff_even]
    exact ⟨a+d+1, by ring⟩
  refine ⟨colour, fun k => upTo (k-1), ?_, ?_, ?_, both, ?_, ?_⟩
  · intro k
    cases k with
    | zero => rfl
    | succ k =>
      simp only [Nat.add_sub_cancel]
      have : upTo k * 2 = (k+1)*k := by
        induction k with
        | zero => rfl
        | succ k ih => rw [upTo, add_mul, ih]; ring
      omega
  · intro n hn
    have h1 : n ≤ upTo (blockOf n) := Nat.find_spec (reached n)
    have ne : blockOf n ≠ 0 := by intro z; rw [z] at h1; simp [upTo] at h1; omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero ne
    have h2 : upTo k < n := not_le.mp (Nat.find_min (reached n) (show k < blockOf n by omega))
    rw [hk, Nat.succ_eq_add_one, upTo] at h1
    exact ⟨k+1, by omega, n-upTo k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp; omega⟩
  · intro k hk i hi
    rw [Finset.mem_Icc] at hi
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have := col (k := k) (i := i-1) (by omega)
    rwa [show upTo k + 1 + (i-1) = upTo (k+1-1) + i by simp; omega] at this
  · rintro ⟨a, ha, d, hd, e, he⟩
    obtain ⟨⟨t, ht⟩, u, hu⟩ := both a ha d hd
    rw [he] at ht hu
    simp [ht] at hu
  · intro k hk
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact ⟨upTo k + 1, by omega, _, fun t ht => by rw [mul_one]; exact col (by omega)⟩

end Arche.Lessons.Next.N14Return.NoEndlessRow
