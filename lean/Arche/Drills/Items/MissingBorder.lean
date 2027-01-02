import Arche.Lessons.RealLine.Sequences

set_option autoImplicit false

namespace Arche.Drills.Items.MissingBorder

/-!
Certificates for the drills of
`library/drills/dev.ana.line.supremum.the-missing-border.yaml`.

*Among the fractions* means: in the ordered field `ℚ`. So `IsLUB S b` for `S : Set ℚ` says that the
fraction `b` is an upper bound of `S` and that no smaller fraction is one. A sequence `x₁, x₂, x₃, …` is a
function `x` on the natural numbers, and its first term is `x 0`.
-/

open Filter Topology Set
open Arche.Lessons.RealLine

/-! ### The step -/

/-- The step for the square `a`. For `a > 1` and `r > 0` it goes up if `r² < a`, goes down if `r² > a`, and
leaves `r` where it is if `r² = a`. For `a = 2` it is `r' = (2r + 2) / (r + 2)`. -/
def step {K : Type*} [Field K] (a r : K) : K := (a * r + a) / (r + a)

section step

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {a r : K}

theorem step_pos (ha : 1 < a) (hr : 0 < r) : 0 < step a r := by
  unfold step
  have : 0 < a := one_pos.trans ha
  positivity

theorem step_sub (ha : 1 < a) (hr : 0 < r) : step a r - r = (a - r ^ 2) / (r + a) := by
  have : r + a ≠ 0 := by linarith
  unfold step
  field_simp
  ring

theorem step_sq (ha : 1 < a) (hr : 0 < r) :
    step a r ^ 2 - a = a * (a - 1) * (r ^ 2 - a) / (r + a) ^ 2 := by
  have : r + a ≠ 0 := by linarith
  unfold step
  field_simp
  ring

/-- For `a > 1` and `r > 0` with `r² < a` the step goes up, and its square stays below `a`. -/
theorem step_below (ha : 1 < a) (hr : 0 < r) (h : r ^ 2 < a) : r < step a r ∧ step a r ^ 2 < a := by
  have h1 : 0 < step a r - r := step_sub ha hr ▸ div_pos (by linarith) (by linarith)
  have h2 : step a r ^ 2 - a < 0 := step_sq ha hr ▸ div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (mul_pos (by linarith) (by linarith)) (by linarith))
    (pow_pos (by linarith) 2)
  exact ⟨by linarith, by linarith⟩

/-- For `a > 1` and `r > 0` with `r² > a` the step goes down, and its square stays above `a`. -/
theorem step_above (ha : 1 < a) (hr : 0 < r) (h : a < r ^ 2) : step a r < r ∧ a < step a r ^ 2 := by
  have h1 : step a r - r < 0 := step_sub ha hr ▸ div_neg_of_neg_of_pos (by linarith) (by linarith)
  have h2 : 0 < step a r ^ 2 - a := step_sq ha hr ▸ div_pos
    (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (pow_pos (by linarith) 2)
  exact ⟨by linarith, by linarith⟩

/-- All positive numbers of `K` whose square is less than `a`. -/
def lower (K : Type*) [Field K] [LinearOrder K] (a : K) : Set K := {x | 0 < x ∧ x ^ 2 < a}

/-- A positive number whose square is not less than `a` is an upper bound of `lower K a`. -/
theorem bound_of_sq (hr : 0 < r) (h : a ≤ r ^ 2) : r ∈ upperBounds (lower K a) := fun x hx => by
  by_contra hxr
  have := pow_lt_pow_left₀ (not_le.1 hxr) hr.le two_ne_zero
  exact lt_asymm (this.trans hx.2) (lt_of_le_of_ne h fun e => by rw [e] at hx; exact lt_asymm this hx.2)

/-- For the square `2` the number `1` is in the set, and `2` is an upper bound. -/
theorem one_two : (1 : K) ∈ lower K 2 ∧ (2 : K) ∈ upperBounds (lower K 2) := by
  have h : (2 : K) ≤ 2 ^ 2 := by norm_num
  exact ⟨⟨one_pos, by rw [one_pow]; exact one_lt_two⟩, bound_of_sq two_pos h⟩

/-- For `a > 1` a least upper bound of `lower K a` has the square `a`. -/
theorem sq_of_isLUB (ha : 1 < a) (h : IsLUB (lower K a) r) : r ^ 2 = a := by
  have hr : 0 < r := one_pos.trans_le (h.1 ⟨one_pos, by simpa using ha⟩)
  rcases lt_trichotomy (r ^ 2) a with h1 | h1 | h1
  · have h2 := step_below ha hr h1
    exact absurd (h.1 ⟨step_pos ha hr, h2.2⟩) (not_le.2 h2.1)
  · exact h1
  · have h2 := step_above ha hr h1
    exact absurd (h.2 (bound_of_sq (step_pos ha hr) h2.2.le)) (not_le.2 h2.1)

end step

/-- No fraction has the square `p`, if `p` is a prime number. -/
theorem sq_ne_prime {p : ℕ} (hp : p.Prime) (x : ℚ) : x ^ 2 ≠ p := by
  intro h
  refine hp.irrational_sqrt ⟨|x|, ?_⟩
  have h1 : (x : ℝ) ^ 2 = p := by exact_mod_cast h
  rw [← h1, Real.sqrt_sq_eq_abs, Rat.cast_abs]

/-! ### Where is the border? -/

/-- Drill `dev.ana.line.supremum.the-missing-border/next-fraction`. If the fraction that follows `17/12` is
`p/q` in lowest terms with `q > 0`, then `p = 58`, `q = 41` and `p² - 2q² = 2`; and `58/41` is in lowest terms and is that
fraction. Furthermore `17² - 2 · 12² = 1`, both fractions have a square above `2`, and the second is
smaller. -/
theorem next_fraction :
    (∀ p q : ℤ, 0 < q → IsCoprime p q →
      (p : ℚ) / q = (2 * (17 / 12) + 2) / (17 / 12 + 2) → p = 58 ∧ q = 41 ∧ p ^ 2 - 2 * q ^ 2 = 2) ∧
    (IsCoprime (58 : ℤ) 41 ∧ (58 / 41 : ℚ) = (2 * (17 / 12) + 2) / (17 / 12 + 2)) ∧
    ((17 : ℤ) ^ 2 - 2 * 12 ^ 2 = 1 ∧ (2 : ℚ) < (17 / 12) ^ 2 ∧ (2 : ℚ) < (58 / 41) ^ 2 ∧
      (58 / 41 : ℚ) < 17 / 12) := by
  have c : IsCoprime (58 : ℤ) 41 := by norm_num
  refine ⟨fun p q hq hc h => ?_, ⟨c, by norm_num⟩, by norm_num⟩
  have h1 : (p : ℚ) / q = (58 : ℤ) / (41 : ℤ) := by rw [h]; norm_num
  obtain ⟨rfl, rfl⟩ := Rat.div_int_inj hq (by norm_num) (Int.isCoprime_iff_gcd_eq_one.1 hc)
    (Int.isCoprime_iff_gcd_eq_one.1 c) h1
  norm_num

/-- Drill `dev.ana.line.supremum.the-missing-border/least-among-fractions`. Among the fractions the first,
the third and the fourth set have the least upper bounds `2`, `1` and `7/5`, and the second set has none.
In the fourth set the condition `x < 7/5` alone decides among the positive fractions. The second set has the upper bound `2`; no fraction
has the square `3`; the upper bounds of the second set are exactly the positive fractions whose square is
more than `3`, and below each of these there is another one. -/
theorem least_among_fractions :
    IsLUB {x : ℚ | 0 < x ∧ x ^ 2 < 4} 2 ∧
    (¬ ∃ b : ℚ, IsLUB {x : ℚ | 0 < x ∧ x ^ 2 < 3} b) ∧
    IsLUB {x : ℚ | ∃ n : ℕ, 1 ≤ n ∧ x = 1 - 1 / n} 1 ∧
    IsLUB {x : ℚ | 0 < x ∧ x ^ 2 < 2 ∧ x < 7 / 5} (7 / 5) ∧
    ((7 / 5 : ℚ) ^ 2 = 49 / 25 ∧ (49 / 25 : ℚ) < 2 ∧
      {x : ℚ | 0 < x ∧ x ^ 2 < 2 ∧ x < 7 / 5} = {x : ℚ | 0 < x ∧ x < 7 / 5}) ∧
    (2 : ℚ) ∈ upperBounds {x : ℚ | 0 < x ∧ x ^ 2 < 3} ∧
    (∀ x : ℚ, x ^ 2 ≠ 3) ∧
    upperBounds {x : ℚ | 0 < x ∧ x ^ 2 < 3} = {x : ℚ | 0 < x ∧ 3 < x ^ 2} ∧
    ∀ x : ℚ, 0 < x → 3 < x ^ 2 → ∃ y : ℚ, 0 < y ∧ 3 < y ^ 2 ∧ y < x := by
  have no3 : ∀ x : ℚ, x ^ 2 ≠ 3 := fun x => by exact_mod_cast sq_ne_prime Nat.prime_three x
  have e : {x : ℚ | 0 < x ∧ x ^ 2 < 2 ∧ x < 7 / 5} = {x : ℚ | 0 < x ∧ x < 7 / 5} := by
    ext x
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, by nlinarith [h.1, h.2], h.2⟩⟩
  have o : ∀ b : ℚ, 0 < b → IsLUB {x : ℚ | 0 < x ∧ x < b} b := fun b hb => isLUB_Ioo hb
  have e4 : {x : ℚ | 0 < x ∧ x ^ 2 < 4} = {x : ℚ | 0 < x ∧ x < 2} := by
    ext x
    exact ⟨fun h => ⟨h.1, by nlinarith [h.1, h.2]⟩, fun h => ⟨h.1, by nlinarith [h.1, h.2]⟩⟩
  refine ⟨e4 ▸ o 2 two_pos, ?_, ⟨?_, fun b hb => ?_⟩, e ▸ o _ (by norm_num),
    ⟨by norm_num, by norm_num, e⟩, bound_of_sq (a := (3 : ℚ)) two_pos (by norm_num), no3, ?_, ?_⟩
  · rintro ⟨b, hb⟩
    exact no3 b (sq_of_isLUB (a := (3 : ℚ)) (by norm_num) hb)
  · rintro _ ⟨n, -, rfl⟩
    have : (0 : ℚ) ≤ 1 / n := by positivity
    linarith
  · by_contra h
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (not_le.1 h))
    have := hb ⟨n + 1, by omega, rfl⟩
    push_cast at this
    linarith
  · refine Subset.antisymm (fun x hx => ?_) fun x hx => bound_of_sq (a := (3 : ℚ)) hx.1 hx.2.le
    have h0 : 0 < x := one_pos.trans_le (hx ⟨one_pos, by norm_num⟩)
    refine ⟨h0, lt_of_le_of_ne (not_lt.1 fun h => ?_) (no3 x).symm⟩
    have h1 := step_below (a := (3 : ℚ)) (by norm_num) h0 h
    exact absurd (hx ⟨step_pos (by norm_num) h0, h1.2⟩) (not_le.2 h1.1)
  · intro x h0 h
    have h1 := step_above (a := (3 : ℚ)) (by norm_num) h0 h
    exact ⟨_, step_pos (by norm_num) h0, h1.2, h1.1⟩

/-! ### The two promises -/

/-- Drill `dev.ana.line.supremum.the-missing-border/first-line-that-fails`. `S` is the set of all numbers
`x > 0` with `x² < 2`. The first line holds among the fractions, and the second fails there: `S` has no
least upper bound. The calculations of the other lines hold in every ordered field, so among the fractions and among the
real numbers: a least upper bound would be at least `1`; for every `s > 0` with `s² < 2` the number
`(2s + 2) / (s + 2)` is in `S` and larger than `s`; for every `s > 0` with `s² > 2` it is an upper bound of
`S` and smaller than `s`; so in both cases `s` is not the least upper bound, and a least upper bound has the
square `2`. Among the real numbers the second line holds as well. -/
theorem first_line_that_fails :
    ((1 : ℚ) ∈ {x : ℚ | 0 < x ∧ x ^ 2 < 2} ∧ (2 : ℚ) ∈ upperBounds {x : ℚ | 0 < x ∧ x ^ 2 < 2}) ∧
    (¬ ∃ s : ℚ, IsLUB {x : ℚ | 0 < x ∧ x ^ 2 < 2} s) ∧
    (∀ (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K],
      ((1 : K) ∈ {x : K | 0 < x ∧ x ^ 2 < 2} ∧ (2 : K) ∈ upperBounds {x : K | 0 < x ∧ x ^ 2 < 2}) ∧
      (∀ s : K, IsLUB {x : K | 0 < x ∧ x ^ 2 < 2} s → 1 ≤ s) ∧
      (∀ s : K, 0 < s → s ^ 2 < 2 →
        (2 * s + 2) / (s + 2) ∈ {x : K | 0 < x ∧ x ^ 2 < 2} ∧ s < (2 * s + 2) / (s + 2) ∧
          ¬ IsLUB {x : K | 0 < x ∧ x ^ 2 < 2} s) ∧
      (∀ s : K, 0 < s → 2 < s ^ 2 →
        (2 * s + 2) / (s + 2) ∈ upperBounds {x : K | 0 < x ∧ x ^ 2 < 2} ∧ (2 * s + 2) / (s + 2) < s ∧
          ¬ IsLUB {x : K | 0 < x ∧ x ^ 2 < 2} s) ∧
      ∀ s : K, IsLUB {x : K | 0 < x ∧ x ^ 2 < 2} s → s ^ 2 = 2) ∧
    ∃ s : ℝ, IsLUB {x : ℝ | 0 < x ∧ x ^ 2 < 2} s ∧ 1 ≤ s := by
  refine ⟨one_two, ?_, fun K _ _ _ => ⟨one_two, fun s hs => hs.1 one_two.1, fun s h0 h => ?_, fun s h0 h => ?_,
      fun s hs => sq_of_isLUB one_lt_two hs⟩, ?_⟩
  · rintro ⟨s, hs⟩
    exact sq_ne_prime Nat.prime_two s (by exact_mod_cast sq_of_isLUB (a := (2 : ℚ)) one_lt_two hs)
  · have h1 := step_below one_lt_two h0 h
    exact ⟨⟨step_pos one_lt_two h0, h1.2⟩, h1.1, fun hs => h.ne (sq_of_isLUB one_lt_two hs)⟩
  · have h1 := step_above one_lt_two h0 h
    exact ⟨bound_of_sq (step_pos one_lt_two h0) h1.2.le, h1.1,
      fun hs => h.ne' (sq_of_isLUB one_lt_two hs)⟩
  · have hs := isLUB_csSup ⟨1, one_two (K := ℝ).1⟩ ⟨2, one_two.2⟩
    exact ⟨_, hs, hs.1 one_two.1⟩

/-- Drill `dev.ana.line.supremum.the-missing-border/crowded-below`. The answer is no: the set `{1, 5}` has
the least upper bound `5` and contains no `x` with `4.9 < x < 5`. In every set with the least upper bound `5`
there is an `x` with `4.9 < x ≤ 5`, and if `5` is not in the set, there is one with `4.9 < x < 5`. -/
theorem crowded_below :
    (¬ ∀ S : Set ℝ, IsLUB S 5 → ∃ x ∈ S, 4.9 < x ∧ x < 5) ∧
    (IsLUB ({1, 5} : Set ℝ) 5 ∧ ¬ ∃ x ∈ ({1, 5} : Set ℝ), 4.9 < x ∧ x < 5) ∧
    (∀ S : Set ℝ, IsLUB S 5 → ∃ x ∈ S, 4.9 < x ∧ x ≤ 5) ∧
    ∀ S : Set ℝ, IsLUB S 5 → (5 : ℝ) ∉ S → ∃ x ∈ S, 4.9 < x ∧ x < 5 := by
  have ex : IsLUB ({1, 5} : Set ℝ) 5 ∧ ¬ ∃ x ∈ ({1, 5} : Set ℝ), 4.9 < x ∧ x < 5 := by
    refine ⟨⟨?_, fun b hb => hb (by simp)⟩, ?_⟩
    · rintro x (rfl | rfl) <;> norm_num
    · rintro ⟨x, rfl | rfl, h⟩ <;> norm_num at h
  have near : ∀ S : Set ℝ, IsLUB S 5 → ∃ x ∈ S, 4.9 < x ∧ x ≤ 5 := fun S hS =>
    hS.exists_between (by norm_num)
  refine ⟨fun h => ex.2 (h _ ex.1), ex, near, fun S hS h5 => ?_⟩
  obtain ⟨x, hx, h1, h2⟩ := near S hS
  exact ⟨x, hx, h1, lt_of_le_of_ne h2 fun e => h5 (e ▸ hx)⟩

/-! ### What follows, and what does not -/

/-- Each further term is the square of the one before. -/
def Squares (x : ℕ → ℝ) : Prop := ∀ n, x (n + 1) = x n ^ 2

/-- A limit of such a sequence satisfies `s = s²`. -/
theorem Squares.limit {x : ℕ → ℝ} (h : Squares x) {s : ℝ} (hs : Tendsto x atTop (𝓝 s)) :
    s = s ^ 2 :=
  tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).2 hs)
    ((hs.pow 2).congr fun n => (h n).symm)

/-- From a number between `0` and `1` on the sequence falls and stays positive. -/
theorem Squares.falls {x : ℕ → ℝ} (h : Squares x) (h0 : 0 < x 0) (h1 : x 0 < 1) (n : ℕ) :
    0 < x n ∧ x n < 1 ∧ x (n + 1) < x n := by
  have key : 0 < x n ∧ x n < 1 := by
    induction n with
    | zero => exact ⟨h0, h1⟩
    | succ n ih => rw [h n]; exact ⟨pow_pos ih.1 2, pow_lt_one₀ ih.1.le ih.2 two_ne_zero⟩
  exact ⟨key.1, key.2, by rw [h n]; nlinarith [key.1, key.2]⟩

/-- Then it converges to `0`. -/
theorem Squares.tendsto_zero {x : ℕ → ℝ} (h : Squares x) (h0 : 0 < x 0) (h1 : x 0 < 1) :
    Tendsto x atTop (𝓝 0) := by
  have f := h.falls h0 h1
  have m : Antitone x := antitone_nat_of_succ_le fun n => (f n).2.2.le
  have t := (Sequences.monotoneLimits x).2 m ⟨0, by rintro _ ⟨n, rfl⟩; exact (f n).1.le⟩
  have e := h.limit t
  have l : sInf (range x) < 1 := (m.le_of_tendsto t 0).trans_lt h1
  have z : sInf (range x) = 0 := by
    have : sInf (range x) * (1 - sInf (range x)) = 0 := by linear_combination e
    exact (mul_eq_zero.1 this).resolve_right (by linarith)
  rwa [z] at t

/-- Drill `dev.ana.line.supremum.the-missing-border/squaring-again`. A limit `s` satisfies `s = s²`, so it is
`0` or `1`. From `1/2` the sequence converges to `0`; from `99/100` it converges to `0` and not to `1`; from
`2` it does not converge at all; from `1` it converges to `1`. The reasons: from a number between `0` and `1`
on the sequence stays positive and falls; from `2` on the first four terms are `2, 4, 16, 256`, and the
terms have no upper bound. There is such a sequence for every first number. -/
theorem squaring_again :
    (∀ x : ℕ → ℝ, Squares x →
      (∀ s, Tendsto x atTop (𝓝 s) → s = s ^ 2 ∧ (s = 0 ∨ s = 1)) ∧
      (x 0 = 1 / 2 → Tendsto x atTop (𝓝 0)) ∧
      (x 0 = 99 / 100 → ¬ Tendsto x atTop (𝓝 1) ∧ Tendsto x atTop (𝓝 0)) ∧
      (x 0 = 2 → (¬ ∃ s, Tendsto x atTop (𝓝 s)) ∧ ¬ BddAbove (range x) ∧
        x 1 = 4 ∧ x 2 = 16 ∧ x 3 = 256) ∧
      (x 0 = 1 → Tendsto x atTop (𝓝 1)) ∧
      (0 < x 0 → x 0 < 1 → ∀ n, 0 < x n ∧ x (n + 1) < x n)) ∧
    ∀ a : ℝ, ∃ x, Squares x ∧ x 0 = a := by
  refine ⟨fun x h => ⟨fun s hs => ⟨h.limit hs, ?_⟩, fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_,
    fun h0 h1 n => ⟨(h.falls h0 h1 n).1, (h.falls h0 h1 n).2.2⟩⟩,
    fun a => ⟨fun n => a ^ 2 ^ n, fun n => ?_, by simp⟩⟩
  · have : s * (s - 1) = 0 := by linear_combination -h.limit hs
    exact (mul_eq_zero.1 this).imp id sub_eq_zero.1
  · exact h.tendsto_zero (by rw [e]; norm_num) (by rw [e]; norm_num)
  · have t := h.tendsto_zero (by rw [e]; norm_num) (by rw [e]; norm_num)
    exact ⟨fun t' => zero_ne_one (tendsto_nhds_unique t t'), t⟩
  · have big : ∀ n : ℕ, (n : ℝ) + 2 ≤ x n := by
      intro n
      induction n with
      | zero => rw [e]; norm_num
      | succ n ih =>
        rw [h n]
        have : (0 : ℝ) ≤ n := n.cast_nonneg
        push_cast
        nlinarith
    have nb : ¬ BddAbove (range x) := by
      rintro ⟨b, hb⟩
      obtain ⟨n, hn⟩ := Bounds.arch.1 b
      linarith [big n, hb (mem_range_self n)]
    have e1 : x 1 = 4 := by rw [h 0, e]; norm_num
    have e2 : x 2 = 16 := by rw [h 1, e1]; norm_num
    exact ⟨fun ⟨s, hs⟩ => nb hs.bddAbove_range, nb, e1, e2, by rw [h 2, e2]; norm_num⟩
  · have c : ∀ n, x n = 1 := by
      intro n
      induction n with
      | zero => exact e
      | succ n ih => rw [h n, ih, one_pow]
    exact tendsto_const_nhds.congr fun n => (c n).symm
  · change a ^ 2 ^ (n + 1) = (a ^ 2 ^ n) ^ 2
    rw [pow_succ, pow_mul]

/-- `x₁ ≤ x₂ ≤ x₃ ≤ ⋯`, and all terms are less than `5`. -/
def RisesBelowFive (x : ℕ → ℝ) : Prop := (∀ n, x n ≤ x (n + 1)) ∧ ∀ n, x n < 5

/-- Drill `dev.ana.line.supremum.the-missing-border/rising-below-five`. Every such sequence converges to its
least upper bound, and this is at most `5`. The other three statements are wrong: `1, 1, 1, …` is such a
sequence, it converges to `1` and not to `5`; the sequence of the numbers `5 - 1/n` is one too, it converges
to `5`, so not to a number less than `5`; and none of these sequences fails to converge. -/
theorem rising_below_five :
    (∀ x, RisesBelowFive x → ∃ s ≤ 5, IsLUB (range x) s ∧ Tendsto x atTop (𝓝 s)) ∧
    (RisesBelowFive (fun _ => 1) ∧ Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) ∧
      ¬ Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 5)) ∧
    (RisesBelowFive (fun n => 5 - 1 / ((n + 1 : ℕ) : ℝ)) ∧
      Tendsto (fun n : ℕ => 5 - 1 / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 5) ∧
      ¬ ∃ s < 5, Tendsto (fun n : ℕ => 5 - 1 / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 s)) ∧
    ¬ ∃ x, RisesBelowFive x ∧ ¬ ∃ s, Tendsto x atTop (𝓝 s) := by
  have main : ∀ x, RisesBelowFive x → ∃ s ≤ 5, IsLUB (range x) s ∧ Tendsto x atTop (𝓝 s) := by
    intro x hx
    have b : (5 : ℝ) ∈ upperBounds (range x) := by rintro _ ⟨n, rfl⟩; exact (hx.2 n).le
    have l := isLUB_csSup (range_nonempty x) ⟨5, b⟩
    exact ⟨_, l.2 b, l, (Sequences.monotoneLimits x).1 (monotone_nat_of_le_succ hx.1) ⟨5, b⟩⟩
  have t : Tendsto (fun n : ℕ => 5 - 1 / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 5) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 5
    simpa using this
  refine ⟨main, ⟨⟨fun _ => le_rfl, fun _ => by norm_num⟩, tendsto_const_nhds, fun h => ?_⟩,
    ⟨⟨fun n => ?_, fun n => ?_⟩, t, ?_⟩, ?_⟩
  · have := tendsto_nhds_unique h tendsto_const_nhds
    norm_num at this
  · have : 1 / ((n + 1 + 1 : ℕ) : ℝ) ≤ 1 / ((n + 1 : ℕ) : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
    linarith
  · have : 0 < 1 / ((n + 1 : ℕ) : ℝ) := by positivity
    linarith
  · rintro ⟨s, hs, h⟩
    exact hs.ne (tendsto_nhds_unique h t)
  · rintro ⟨x, hx, h⟩
    obtain ⟨s, -, -, hs⟩ := main x hx
    exact h ⟨s, hs⟩

/-- Drill `dev.ana.line.supremum.the-missing-border/which-nests`. In each of the four cases every set lies
inside the one before. In the first and in the last case `0` lies in all of them, and it is the only such
number. In the second and in the third case no real number does. For closed intervals `[aₙ, bₙ]` with
`aₙ ≤ bₙ`, each inside the one before, there is always a common number. -/
theorem which_nests :
    (∀ n : ℕ, 1 ≤ n →
      {x : ℝ | 0 ≤ x ∧ x ≤ 1 / ((n + 1 : ℕ) : ℝ)} ⊆ {x : ℝ | 0 ≤ x ∧ x ≤ 1 / (n : ℝ)} ∧
      {x : ℝ | 1 < x ∧ x < 1 + 1 / ((n + 1 : ℕ) : ℝ)} ⊆ {x : ℝ | 1 < x ∧ x < 1 + 1 / (n : ℝ)} ∧
      {x : ℝ | ((n + 1 : ℕ) : ℝ) ≤ x} ⊆ {x : ℝ | (n : ℝ) ≤ x} ∧
      {x : ℝ | -(1 / ((n + 1 : ℕ) : ℝ)) < x ∧ x < 1 / ((n + 1 : ℕ) : ℝ)} ⊆
        {x : ℝ | -(1 / (n : ℝ)) < x ∧ x < 1 / (n : ℝ)}) ∧
    (∀ x : ℝ, (∀ n : ℕ, 1 ≤ n → 0 ≤ x ∧ x ≤ 1 / (n : ℝ)) ↔ x = 0) ∧
    (¬ ∃ x : ℝ, ∀ n : ℕ, 1 ≤ n → 1 < x ∧ x < 1 + 1 / (n : ℝ)) ∧
    (¬ ∃ x : ℝ, ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ x) ∧
    (∀ x : ℝ, (∀ n : ℕ, 1 ≤ n → -(1 / (n : ℝ)) < x ∧ x < 1 / (n : ℝ)) ↔ x = 0) ∧
    ∀ a b : ℕ → ℝ, (∀ n, a n ≤ b n) → (∀ n, Icc (a (n + 1)) (b (n + 1)) ⊆ Icc (a n) (b n)) →
      ∃ s, ∀ n, s ∈ Icc (a n) (b n) := by
  have small : ∀ x : ℝ, 0 < x → ∃ n : ℕ, 1 ≤ n ∧ 1 / (n : ℝ) < x := Bounds.arch.2
  refine ⟨fun n hn => ?_, fun x => ⟨fun h => ?_, ?_⟩,
    fun ⟨x, h⟩ => Sequences.openGap.2.1 ⟨x - 1, fun n hn =>
      ⟨sub_pos.2 (h n hn).1, sub_left_lt_of_lt_add (h n hn).2⟩⟩,
    Sequences.openGap.2.2.2, fun x => ⟨fun h => ?_, ?_⟩, fun a b h1 h2 => ?_⟩
  · have p : (0 : ℝ) < n := by exact_mod_cast hn
    have l : 1 / ((n + 1 : ℕ) : ℝ) ≤ 1 / (n : ℝ) :=
      one_div_le_one_div_of_le p (by push_cast; linarith)
    refine ⟨fun x h => ⟨h.1, h.2.trans l⟩, fun x h => ⟨h.1, h.2.trans_le (add_le_add_right l 1)⟩,
      fun x h => ?_,
      fun x h => ⟨(neg_le_neg l).trans_lt h.1, h.2.trans_le l⟩⟩
    have h' : ((n + 1 : ℕ) : ℝ) ≤ x := h
    push_cast at h'
    exact (by linarith : (n : ℝ) ≤ x)
  · by_contra h0
    obtain ⟨n, hn, l⟩ := small x (lt_of_le_of_ne (h 1 le_rfl).1 (Ne.symm h0))
    exact absurd (h n hn).2 (not_le.2 l)
  · rintro rfl n -
    exact ⟨le_rfl, by positivity⟩
  · by_contra h0
    obtain ⟨n, hn, l⟩ := small |x| (abs_pos.2 h0)
    exact lt_asymm l (abs_lt.2 (h n hn))
  · rintro rfl n hn
    have p : (0 : ℝ) < 1 / n := one_div_pos.2 (by exact_mod_cast hn)
    exact ⟨neg_lt_zero.2 p, p⟩
  · obtain ⟨s, hs, -⟩ := Sequences.nested a b h1 h2
    exact ⟨s, hs⟩

/-- Drill `dev.ana.line.supremum.the-missing-border/ruler-fine-enough`. The smallest `n ≥ 1` with
`1/n < 0.01` is `101`, and the smallest denominator of a fraction strictly between `0.30` and `0.31` is `13`.
For any two numbers `x < y` a ruler with marks at the multiples of `1/n` has a mark strictly between them if
`1/n < y - x`; so for `0.30` and `0.31` every `n ≥ 101` will do. This is not necessary: `4/13`, which is
`0.307…`, lies there, although `1/13` is not less than `0.01`. -/
theorem ruler_fine_enough :
    IsLeast {n : ℕ | 1 ≤ n ∧ 1 / (n : ℝ) < 0.01} 101 ∧
    IsLeast {q : ℕ | 1 ≤ q ∧ ∃ p : ℤ, 0.30 < (p : ℝ) / q ∧ (p : ℝ) / q < 0.31} 13 ∧
    (∀ (x y : ℝ) (n : ℕ), 1 ≤ n → 1 / (n : ℝ) < y - x → ∃ k : ℤ, x < (k : ℝ) / n ∧ (k : ℝ) / n < y) ∧
    (∀ n : ℕ, 101 ≤ n → 1 / (n : ℝ) < 0.01 ∧ ∃ k : ℤ, 0.30 < (k : ℝ) / n ∧ (k : ℝ) / n < 0.31) ∧
    ((0.307 : ℝ) < 4 / 13 ∧ (4 / 13 : ℝ) < 0.308 ∧ ¬ (1 / 13 : ℝ) < 0.01) := by
  have ruler : ∀ (x y : ℝ) (n : ℕ), 1 ≤ n → 1 / (n : ℝ) < y - x →
      ∃ k : ℤ, x < (k : ℝ) / n ∧ (k : ℝ) / n < y := by
    intro x y n hn h
    have p : (0 : ℝ) < n := by exact_mod_cast hn
    have g := (div_lt_iff₀ p).1 h
    refine ⟨⌊x * n⌋ + 1, (lt_div_iff₀ p).2 ?_, (div_lt_iff₀ p).2 ?_⟩
    · push_cast; exact Int.lt_floor_add_one _
    · push_cast; linarith [Int.floor_le (x * n)]
  have fine : ∀ n : ℕ, 101 ≤ n → 1 / (n : ℝ) < 0.01 := fun n hn => by
    have p : (101 : ℝ) ≤ n := by exact_mod_cast hn
    rw [div_lt_iff₀ (by linarith)]
    linarith
  refine ⟨⟨⟨by norm_num, fine 101 le_rfl⟩, fun n hn => ?_⟩,
    ⟨⟨by norm_num, 4, by norm_num, by norm_num⟩, fun q hq => ?_⟩, ruler,
    fun n hn => ⟨fine n hn, ruler _ _ n (by omega) ((fine n hn).trans_le (by norm_num))⟩, by norm_num⟩
  · have p : (0 : ℝ) < n := by exact_mod_cast hn.1
    have g := (div_lt_iff₀ p).1 hn.2
    have : (100 : ℝ) < n := by linarith
    exact_mod_cast this
  · obtain ⟨h1, k, h2, h3⟩ := hq
    have p : (0 : ℝ) < q := by exact_mod_cast h1
    have g2 : (30 * q : ℝ) < 100 * k := by linarith [(lt_div_iff₀ p).1 h2]
    have g3 : (100 * k : ℝ) < 31 * q := by linarith [(div_lt_iff₀ p).1 h3]
    have g2' : 30 * (q : ℤ) < 100 * k := by exact_mod_cast g2
    have g3' : 100 * k < 31 * (q : ℤ) := by exact_mod_cast g3
    by_contra h
    have : q ≤ 12 := by omega
    interval_cases q <;> omega

/-- Drill `dev.ana.line.supremum.the-missing-border/known-from-below`. The answer is yes: if every fraction
that is smaller than `x` is also smaller than `y`, then `x ≤ y`. For if `y < x`, there is a fraction `r` with
`y < r < x`; it is smaller than `x` and not smaller than `y`. -/
theorem known_from_below :
    (∀ x y : ℝ, (∀ r : ℚ, (r : ℝ) < x → (r : ℝ) < y) → x ≤ y) ∧
    ∀ x y : ℝ, y < x → ∃ r : ℚ, y < r ∧ (r : ℝ) < x ∧ ¬ (r : ℝ) < y := by
  have key : ∀ x y : ℝ, y < x → ∃ r : ℚ, y < r ∧ (r : ℝ) < x ∧ ¬ (r : ℝ) < y := fun x y h => by
    obtain ⟨r, h1, h2⟩ := (Bounds.dense h).1
    exact ⟨r, h1, h2, h1.not_gt⟩
  refine ⟨fun x y h => not_lt.1 fun hyx => ?_, key⟩
  obtain ⟨r, -, h2, h3⟩ := key x y hyx
  exact h3 (h r h2)

end Arche.Drills.Items.MissingBorder
