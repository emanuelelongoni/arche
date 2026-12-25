import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Periodic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Arche.Developments.Postman.Claim7

/-!
Certificate for the claim `m7` of `dev.set.numbers.recursion.postman`, the problem "Why the decimals of
a fraction repeat".
-/

/-- The remainders in the division of `p` by `q`: `x_0 = p` and `x_{i+1} = 10 x_i mod q`. -/
def rest (p q : ℕ) : ℕ → ℕ
  | 0 => p
  | i + 1 => 10 * rest p q i % q

/-- The digit `d_i`, the whole part of `10 x_i / q`. -/
def digit (p q i : ℕ) : ℕ := 10 * rest p q i / q

theorem rest_lt {p q : ℕ} (h : p < q) (i : ℕ) : rest p q i < q := by
  cases i with
  | zero => exact h
  | succ i => exact Nat.mod_lt _ (Nat.zero_lt_of_lt h)

/-- After a second visit the walk repeats itself. -/
theorem repeats {p q m n : ℕ} (h : rest p q m = rest p q n) (k : ℕ) :
    rest p q (m + k) = rest p q (n + k) := by
  induction k with
  | zero => exact h
  | succ k ih => rw [← Nat.add_assoc, ← Nat.add_assoc, rest, rest, ih]

/-- Among the first `q + 1` stations some house comes twice. -/
theorem visited_twice {p q : ℕ} (h : p < q) : ∃ m n, m < n ∧ n ≤ q ∧ rest p q m = rest p q n := by
  obtain ⟨a, ha, b, hb, hne, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (q + 1)) (t := Finset.range q) (by simp) (f := rest p q)
    fun i _ => Finset.mem_coe.2 (Finset.mem_range.2 (rest_lt h i))
  rw [Finset.mem_range] at ha hb
  rcases Nat.lt_or_gt_of_ne hne with hl | hl
  exacts [⟨a, b, hl, by omega, e⟩, ⟨b, a, hl, by omega, e.symm⟩]

/-- If `q` and `10` are coprime, no two houses have the same next house. -/
theorem next_injective {q : ℕ} (hq : Nat.Coprime q 10) :
    ∀ x < q, ∀ y < q, 10 * x % q = 10 * y % q → x = y := fun x hx y hy e => by
  have h : x ≡ y [MOD q] := Nat.ModEq.cancel_left_of_coprime (c := 10) hq e
  exact Nat.ModEq.eq_of_lt_of_lt h hx hy

/-- Then one can go back to the beginning. -/
theorem back_to_start {p q : ℕ} (h : p < q) (hq : Nat.Coprime q 10) (k : ℕ) :
    ∀ m, rest p q m = rest p q (m + k) → rest p q 0 = rest p q k := by
  intro m
  induction m with
  | zero => intro e; rwa [Nat.zero_add] at e
  | succ m ih =>
    intro e
    rw [Nat.add_right_comm, rest, rest] at e
    exact ih (next_injective hq _ (rest_lt h m) _ (rest_lt h (m + k)) e)

/-- What is left after `n` digits. -/
theorem partial_sum {p q : ℕ} (hq : 0 < q) (n : ℕ) :
    ∑ i ∈ Finset.range n, (digit p q i : ℝ) / 10 ^ (i + 1) =
      (p : ℝ) / q - (rest p q n : ℝ) / q * (1 / 10) ^ n := by
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hq.ne'
  induction n with
  | zero => simp [rest]
  | succ n ih =>
    have e : (q : ℝ) * digit p q n + rest p q (n + 1) = 10 * rest p q n := by
      exact_mod_cast Nat.div_add_mod (10 * rest p q n) q
    rw [Finset.sum_range_succ, ih, one_div, inv_pow, inv_pow, pow_succ]
    field_simp
    linear_combination e

theorem digits_sum {p q : ℕ} (h : p < q) :
    HasSum (fun i => (digit p q i : ℝ) / 10 ^ (i + 1)) ((p : ℝ) / q) := by
  have hq : 0 < q := Nat.zero_lt_of_lt h
  have hq' : (0 : ℝ) < q := Nat.cast_pos.2 hq
  rw [hasSum_iff_tendsto_nat_of_nonneg fun i => by positivity]
  have h0 : Filter.Tendsto (fun n => (rest p q n : ℝ) / q * (1 / 10) ^ n) Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun n => by positivity) (fun n => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 10 : ℝ)) (by norm_num) (by norm_num))
    refine mul_le_of_le_one_left (by positivity) ((div_le_one hq').2 ?_)
    exact_mod_cast (rest_lt h n).le
  simp only [partial_sum hq]
  simpa using h0.const_sub ((p : ℝ) / q)

/-- The remainders of `1/12` are `4` from the place 2 on. -/
theorem rest_twelve (i : ℕ) : rest 1 12 (i + 2) = 4 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Nat.add_right_comm, rest, ih]

/-- The claim `m7`. -/
theorem certificate :
    (∀ p q : ℕ, 2 ≤ q → p < q →
      -- the remainders and the digits
      (rest p q 0 = p ∧ (∀ i, rest p q (i + 1) = 10 * rest p q i % q) ∧
        ∀ i, rest p q i < q ∧ digit p q i = ⌊(10 * rest p q i : ℝ) / q⌋₊ ∧ digit p q i ≤ 9) ∧
      -- `p/q` is the sum of the `d_i / 10^(i+1)`
      HasSum (fun i => (digit p q i : ℝ) / 10 ^ (i + 1)) ((p : ℝ) / q) ∧
      -- both sequences are periodic from some place on
      (∃ m k, 1 ≤ k ∧ ∀ i ≥ m, rest p q (i + k) = rest p q i ∧ digit p q (i + k) = digit p q i) ∧
      -- if `q` and `10` are coprime, the map is injective and all is periodic from the beginning
      (Nat.Coprime q 10 →
        Set.InjOn (fun x => 10 * x % q) {x | x < q} ∧
        ∃ k, 1 ≤ k ∧ ∀ i, rest p q (i + k) = rest p q i ∧ digit p q (i + k) = digit p q i)) ∧
    -- `1/7`
    ((List.range 7).map (rest 1 7) = [1, 3, 2, 6, 4, 5, 1] ∧
      (List.range 6).map (digit 1 7) = [1, 4, 2, 8, 5, 7] ∧ ∀ i, digit 1 7 (i + 6) = digit 1 7 i) ∧
    -- `1/12`: the digits are `0, 8, 3, 3, ...`, and never `0` or `8` again
    (digit 1 12 0 = 0 ∧ digit 1 12 1 = 8 ∧ (∀ i ≥ 2, digit 1 12 i = 3) ∧
      ¬ ∃ k, 1 ≤ k ∧ ∀ i, digit 1 12 (i + k) = digit 1 12 i) := by
  have dig : ∀ {p q a b : ℕ}, rest p q a = rest p q b →
      rest p q a = rest p q b ∧ digit p q a = digit p q b := fun e => ⟨e, by rw [digit, e, digit]⟩
  have tw : ∀ i ≥ 2, digit 1 12 i = 3 := fun i hi => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [digit, rest_twelve]
  refine ⟨fun p q _ h => ⟨⟨rfl, fun _ => rfl, fun i => ⟨rest_lt h i, ?_, ?_⟩⟩, digits_sum h, ?_,
    fun hc => ⟨fun x hx y hy e => next_injective hc x hx y hy e, ?_⟩⟩,
    ⟨by decide, by decide, fun i => ?_⟩, by decide, by decide, tw, ?_⟩
  · rw [digit, ← Nat.floor_div_eq_div (K := ℝ)]
    push_cast
    rfl
  · have := rest_lt h i
    exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
  · obtain ⟨m, n, hl, -, e⟩ := visited_twice h
    refine ⟨m, n - m, by omega, fun i hi => dig ?_⟩
    have := repeats e (i - m)
    rw [show i + (n - m) = n + (i - m) by omega, ← this, Nat.add_sub_cancel' hi]
  · obtain ⟨m, n, hl, -, e⟩ := visited_twice h
    refine ⟨n - m, by omega, fun i => dig ?_⟩
    have h0 := back_to_start h hc (n - m) m (by rwa [Nat.add_sub_cancel' hl.le])
    have := repeats h0 i
    rw [Nat.zero_add] at this
    rw [Nat.add_comm, this]
  · have := repeats (p := 1) (q := 7) (m := 0) (n := 6) (by decide) i
    rw [Nat.zero_add] at this
    exact (dig (by rw [Nat.add_comm, this])).2
  · rintro ⟨k, hk, hp⟩
    have h1 := hp 1
    rw [tw (1 + k) (by omega)] at h1
    exact absurd h1 (by decide)

end Arche.Developments.Postman.Claim7
