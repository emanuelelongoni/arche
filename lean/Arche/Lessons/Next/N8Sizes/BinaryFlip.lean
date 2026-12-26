import Mathlib.Analysis.Real.Cardinality
import Mathlib.Tactic

/-! `set.match.false-binary-flip`: flipping the binary digits on the diagonal can give a number
of the list. Rows and places are counted from `0` here, so `x i` is `x_{i+1}` of the atom, and the
digit `a k` stands at the place `k + 1` after the point. -/

namespace Arche.Lessons.Next.N8Sizes.BinaryFlip

/-- The number `0.a₁a₂a₃…` in the system with base `B`, for digits `0` and `1`. -/
noncomputable def value (B : ℝ) (a : ℕ → Bool) : ℝ := ∑' k, ((a k).toNat : ℝ) / B ^ (k + 1)

/-- The row of flipped digits on the diagonal. -/
def flip (d : ℕ → ℕ → Bool) (n : ℕ) : Bool := !(d n n)

/-- Step 1. The digits of the list: `1000…`, and for the later rows a single `1` one place after
the diagonal. -/
def digit (n k : ℕ) : Bool := if n = 0 then decide (k = 0) else decide (k = n + 1)

/-- A row with a single `1`. -/
lemma value_single (a : ℕ → Bool) (j : ℕ) (h : ∀ k, a k = decide (k = j)) :
    value 2 a = 1 / 2 ^ (j + 1) := by
  rw [value, tsum_eq_single j]
  · simp [h]
  · intro k hk
    simp [h, hk]

/-- Step 1. `x₁ = 1/2`. -/
lemma value_first : value 2 (digit 0) = 1 / 2 := by
  rw [value_single _ 0 (by simp [digit])]
  norm_num

/-- Step 1. `xₙ = 2^{-(n+1)}` for `n ≥ 2`. -/
lemma value_later (n : ℕ) (hn : n ≠ 0) : value 2 (digit n) = 1 / 2 ^ (n + 2) :=
  value_single _ (n + 1) (by simp [digit, hn])

/-- Step 1. The digits on the diagonal are `1, 0, 0, 0, …`, so the flipped ones are
`0, 1, 1, 1, …`. -/
lemma flip_digit (n : ℕ) : digit n n = decide (n = 0) ∧ flip digit n = decide (n ≠ 0) := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · decide
  · have : n ≠ 0 := h.ne'
    simp [flip, digit, this]

/-- Step 2. `0.0111… = 1/4 + 1/8 + 1/16 + ⋯ = 1/2`. -/
lemma value_flip : value 2 (flip digit) = 1 / 2 := by
  have tail : HasSum (fun k : ℕ => (1 : ℝ) / 4 * (1 / 2) ^ k) (1 / 2) := by
    have := (hasSum_geometric_two).mul_left ((1 : ℝ) / 4)
    norm_num at this ⊢
    exact this
  have all : HasSum (fun k : ℕ => ((flip digit k).toNat : ℝ) / 2 ^ (k + 1)) (1 / 2) := by
    rw [← hasSum_nat_add_iff' 1]
    have h0 : (flip digit 0).toNat = 0 := by decide
    simp only [Finset.sum_range_one, h0, Nat.cast_zero, zero_div, sub_zero]
    refine tail.congr_fun ?_
    intro k
    have : (flip digit (k + 1)).toNat = 1 := by rw [(flip_digit (k + 1)).2]; simp
    rw [this, pow_add, pow_add, one_div_pow]
    push_cast
    field_simp
    norm_num
  exact all.tsum_eq

/-- The last paragraph. The row of flipped digits differs from the row `n` at the place `n`. -/
lemma flip_ne (d : ℕ → ℕ → Bool) (n : ℕ) : flip d ≠ d n := by
  intro h
  have := congrFun h n
  simp [flip] at this

/-- The last paragraph. In the decimal system different rows of zeros and ones give different
numbers. -/
lemma decimal_injective : Function.Injective (value 10) := by
  have e : ∀ a, value 10 a = 1 / 10 * Cardinal.cantorFunction (1 / 10) a := by
    intro a
    rw [value, Cardinal.cantorFunction, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    cases h : a k <;> simp [Cardinal.cantorFunctionAux, h, pow_succ, mul_comm]
  intro a b h
  rw [e, e] at h
  exact Cardinal.cantorFunction_injective (by norm_num) (by norm_num)
    (mul_left_cancel₀ (by norm_num) h)

/-- `set.match.false-binary-flip.witness`. The list `1/2, 1/8, 1/16, …` with its usual binary
digits (no row ends in ones only) lies in `[0, 1)`, and the flipped number is its first entry. So
the claim is false. What is true: the flipped row is not a row of the table, no list contains all
rows, and in the decimal system the flipped number is new. -/
theorem binary_flip :
    -- the example
    (value 2 (digit 0) = 1 / 2 ∧ (∀ n, n ≠ 0 → value 2 (digit n) = 1 / 2 ^ (n + 2)) ∧
      (∀ n N, ∃ k ≥ N, digit n k = false) ∧
      value 2 (flip digit) = 1 / 2 ∧ value 2 (flip digit) = value 2 (digit 0)) ∧
    -- the claim is false
    (¬ ∀ (x : ℕ → ℝ) (d : ℕ → ℕ → Bool), (∀ n, 0 ≤ x n ∧ x n < 1) → (∀ n, x n = value 2 (d n)) →
      ∀ n, value 2 (flip d) ≠ x n) ∧
    -- what is true
    (∀ (d : ℕ → ℕ → Bool) (n : ℕ), flip d n ≠ d n n) ∧
    (¬ ∃ d : ℕ → ℕ → Bool, Function.Surjective d) ∧
    Function.Injective (value 10) ∧
    (∀ (d : ℕ → ℕ → Bool) (n : ℕ), value 10 (flip d) ≠ value 10 (d n)) := by
  have same : value 2 (flip digit) = value 2 (digit 0) := value_flip.trans value_first.symm
  refine ⟨⟨value_first, value_later, ?_, value_flip, same⟩, ?_, ?_, ?_, decimal_injective,
    fun d n h => flip_ne d n (decimal_injective h)⟩
  · intro n N
    refine ⟨N + n + 2, by omega, ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp [digit]
    · have : n ≠ 0 := h.ne'
      simp only [digit, this, ite_false, decide_eq_false_iff_not]
      omega
  · intro claim
    refine claim (fun n => value 2 (digit n)) digit (fun n => ?_) (fun _ => rfl) 0 same
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp only [value_first]; norm_num
    · simp only [value_later n h.ne']
      refine ⟨by positivity, ?_⟩
      rw [div_lt_one (by positivity)]
      exact one_lt_pow₀ (by norm_num) (by omega)
  · intro d n
    simp [flip]
  · rintro ⟨d, hd⟩
    obtain ⟨n, hn⟩ := hd (flip d)
    exact flip_ne d n hn.symm

end Arche.Lessons.Next.N8Sizes.BinaryFlip
