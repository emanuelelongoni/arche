import Arche.Lessons.First.W9Series.Recurrence
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

set_option autoImplicit false

namespace Arche.Drills.Items.RecurrenceKnows

open Filter Topology
open Arche.Lessons.First.W9Series.Recurrence (Homogeneous WithRightSide charPoly root_iff)

/-!
Certificates for the drills of `library/drills/dev.comb.genfun.solutions.recurrence-knows.yaml`.

From the lesson `Recurrence`: `Homogeneous c a` says that the sequence `a` satisfies the linear recurrence
of order `r` with the coefficients `c : Fin r → R`, `WithRightSide c d a` the same with `d n` added on the
right, and `charPoly c` is the characteristic polynomial.
-/

/-- The rule `aₙ = p aₙ₋₁ + q aₙ₋₂` for all `n ≥ 2`. -/
def Rule (p q : ℝ) (a : ℕ → ℝ) : Prop := ∀ n, 2 ≤ n → a n = p * a (n - 1) + q * a (n - 2)

lemma rule_iff (p q : ℝ) (a : ℕ → ℝ) :
    Rule p q a ↔ ∀ n, a (n + 2) = p * a (n + 1) + q * a n := by
  refine ⟨fun h n => h (n + 2) (by omega), fun h n hn => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact h m

/-- Two solutions with the same first two terms are equal. -/
lemma rule_ext {p q : ℝ} {a b : ℕ → ℝ} (ha : Rule p q a) (hb : Rule p q b) (h0 : a 0 = b 0)
    (h1 : a 1 = b 1) (n : ℕ) : a n = b n := by
  rw [rule_iff] at ha hb
  induction n using Nat.twoStepInduction with
  | zero => exact h0
  | one => exact h1
  | more n x y => rw [ha, hb, x, y]

/-! ### What is determined? -/

/-- The rule of the Fibonacci numbers: `aₙ = aₙ₋₁ + aₙ₋₂` for all `n ≥ 2`. -/
def FibRule (a : ℕ → ℝ) : Prop := ∀ n, 2 ≤ n → a n = a (n - 1) + a (n - 2)

lemma fibRule_iff (a : ℕ → ℝ) : FibRule a ↔ ∀ n, a (n + 2) = a (n + 1) + a n := by
  simpa [Rule, FibRule] using rule_iff 1 1 a

/-- The five new sequences, made from `a` and `b`. -/
def new (a b : ℕ → ℝ) : Fin 5 → ℕ → ℝ :=
  ![fun n => a n + b n, fun n => a n * b n, fun n => a (n + 1), fun n => 3 * a n, fun n => a n + 1]

/-- Drill `dev.comb.genfun.solutions.recurrence-knows/new-solutions`. The options that obey the rule for all
`a` and `b` are exactly `0`, `2` and `3`. Every multiple of a solution is a solution. The sequence
`0, 1, 1, 2, …` is a solution whose squares are not one: they begin with `0, 1, 1, 4`. If `1` is added to
every term of a solution, the right side is always `1` more than the left side, so the result is never a
solution. -/
theorem new_solutions :
    (∀ i, (∀ a b, FibRule a → FibRule b → FibRule (new a b i)) ↔ i = 0 ∨ i = 2 ∨ i = 3) ∧
    (∀ (s : ℝ) (a : ℕ → ℝ), FibRule a → FibRule fun n => s * a n) ∧
    (∃ a, FibRule a ∧ a 0 = 0 ∧ a 1 = 1 ∧ a 2 = 1 ∧ a 3 = 2 ∧ ¬ FibRule fun n => a n * a n) ∧
    (∀ a, FibRule a → (∀ n, 2 ≤ n → (a (n - 1) + 1) + (a (n - 2) + 1) = (a n + 1) + 1) ∧
      ¬ FibRule fun n => a n + 1) := by
  have mul (s : ℝ) (a : ℕ → ℝ) (h : FibRule a) : FibRule fun n => s * a n := fun n hn => by
    simp only [h n hn, mul_add]
  have fib : FibRule fun n => (Nat.fib n : ℝ) := by
    rw [fibRule_iff]
    intro n
    rw [Nat.fib_add_two]
    push_cast
    ring
  have squares : ¬ FibRule fun n => (Nat.fib n : ℝ) * Nat.fib n := fun h => by
    have := h 3 (by omega)
    norm_num [Nat.fib_add_two] at this
  have one (a : ℕ → ℝ) (h : FibRule a) :
      (∀ n, 2 ≤ n → (a (n - 1) + 1) + (a (n - 2) + 1) = (a n + 1) + 1) ∧
        ¬ FibRule fun n => a n + 1 := by
    have step (n : ℕ) (hn : 2 ≤ n) : (a (n - 1) + 1) + (a (n - 2) + 1) = (a n + 1) + 1 := by
      rw [h n hn]; ring
    refine ⟨step, fun k => ?_⟩
    have := (k 2 le_rfl).trans (step 2 le_rfl)
    linarith
  refine ⟨fun i => ⟨fun h => ?_, ?_⟩, mul,
    ⟨_, fib, by simp, by simp, by simp, by norm_num [Nat.fib_add_two], squares⟩, one⟩
  · fin_cases i
    · simp
    · exact (squares (h _ _ fib fib)).elim
    · simp
    · simp
    · exact ((one _ fib).2 (h _ _ fib fib)).elim
  · rintro (rfl | rfl | rfl) a b ha hb
    · intro n hn
      simp only [new, Matrix.cons_val_zero, ha n hn, hb n hn]
      ring
    · rw [fibRule_iff] at ha ⊢
      exact fun n => ha (n + 1)
    · exact mul 3 a ha

/-- Drill `dev.comb.genfun.solutions.recurrence-knows/two-later-terms`. Yes: two solutions of
`aₙ = aₙ₋₁ + aₙ₋₂` with the same terms at the places `5` and `6` are equal, because one can go back with
`aₙ₋₂ = aₙ - aₙ₋₁`. With the rule `aₙ = 2 aₙ₋₁ + 0 · aₙ₋₂` this fails: the term `a₀` can be changed at will
in every solution, and all other terms stay. So two different solutions agree at `5` and `6`. -/
theorem two_later_terms :
    (∀ a b, FibRule a → FibRule b → a 5 = b 5 → a 6 = b 6 → ∀ n, a n = b n) ∧
    (∀ a, FibRule a → ∀ n, 2 ≤ n → a (n - 2) = a n - a (n - 1)) ∧
    (∀ a, Rule 2 0 a → ∀ x, Rule 2 0 (Function.update a 0 x)) ∧
    (∃ a b, Rule 2 0 a ∧ Rule 2 0 b ∧ a 5 = b 5 ∧ a 6 = b 6 ∧ a 0 ≠ b 0) := by
  have change (a : ℕ → ℝ) (h : Rule 2 0 a) (x : ℝ) : Rule 2 0 (Function.update a 0 x) := by
    rw [rule_iff] at h ⊢
    intro n
    simp [Function.update_of_ne, h n]
  refine ⟨fun a b ha hb h5 h6 => ?_, fun a h n hn => by rw [h n hn]; ring, change,
    fun _ => 0, Function.update (fun _ => 0) 0 1, ?_, change _ ?_ 1, ?_, ?_, ?_⟩
  · have key : a 0 = b 0 ∧ a 1 = b 1 := by
      rw [fibRule_iff] at ha hb
      have := ha 0; have := ha 1; have := ha 2; have := ha 3; have := ha 4
      have := hb 0; have := hb 1; have := hb 2; have := hb 3; have := hb 4
      norm_num at *
      constructor <;> linarith
    exact rule_ext (p := 1) (q := 1) (by simpa [Rule, FibRule] using ha)
      (by simpa [Rule, FibRule] using hb) key.1 key.2
  all_goals simp [Rule]

/-! ### Find the coordinates -/

/-- Drill `dev.comb.genfun.solutions.recurrence-knows/two-and-three`. The conditions of the drill describe
exactly the sequence `2 · 3ⁿ - 2ⁿ`, and `u = 2`, `v = -1` are the only numbers with
`aₙ = u · 3ⁿ + v · 2ⁿ` for all `n`. The polynomial factors as in the explanation, the two equations for `u`
and `v` have this one solution, and `a₂ = 14`. -/
theorem two_and_three :
    (∀ a : ℕ → ℝ, (a 0 = 1 ∧ a 1 = 4 ∧ ∀ n, 2 ≤ n → a n = 5 * a (n - 1) - 6 * a (n - 2)) ↔
      ∀ n, a n = 2 * 3 ^ n + (-1) * 2 ^ n) ∧
    (∀ a : ℕ → ℝ, a 0 = 1 → a 1 = 4 → (∀ n, 2 ≤ n → a n = 5 * a (n - 1) - 6 * a (n - 2)) →
      a 2 = 14 ∧ ∀ u v : ℝ, (∀ n, a n = u * 3 ^ n + v * 2 ^ n) ↔ u = 2 ∧ v = -1) ∧
    (∀ T : ℝ, T ^ 2 - 5 * T + 6 = (T - 2) * (T - 3)) ∧
    (∀ u v : ℝ, u + v = 1 ∧ 3 * u + 2 * v = 4 ↔ u = 2 ∧ v = -1) := by
  have eqs (u v : ℝ) : u + v = 1 ∧ 3 * u + 2 * v = 4 ↔ u = 2 ∧ v = -1 :=
    ⟨fun h => ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩, by rintro ⟨rfl, rfl⟩; norm_num⟩
  have sol : Rule 5 (-6) fun n => 2 * 3 ^ n + (-1) * 2 ^ n := by
    rw [rule_iff]; intro n; ring
  have same (a : ℕ → ℝ) : (∀ n, 2 ≤ n → a n = 5 * a (n - 1) - 6 * a (n - 2)) ↔ Rule 5 (-6) a := by
    simp [Rule, sub_eq_add_neg]
  have all (a : ℕ → ℝ) : (a 0 = 1 ∧ a 1 = 4 ∧ ∀ n, 2 ≤ n → a n = 5 * a (n - 1) - 6 * a (n - 2)) ↔
      ∀ n, a n = 2 * 3 ^ n + (-1) * 2 ^ n := by
    rw [same]
    constructor
    · rintro ⟨h0, h1, h⟩
      exact rule_ext h sol (by rw [h0]; norm_num) (by rw [h1]; norm_num)
    · intro h
      exact ⟨by rw [h]; norm_num, by rw [h]; norm_num, by rwa [funext h]⟩
  refine ⟨all, fun a h0 h1 h => ?_, fun T => by ring, eqs⟩
  have f := (all a).1 ⟨h0, h1, h⟩
  refine ⟨by rw [f]; norm_num, fun u v => ⟨fun k => (eqs u v).1 ⟨?_, ?_⟩, ?_⟩⟩
  · have := k 0
    rw [h0] at this
    simpa using this.symm
  · have := k 1
    rw [h1] at this
    linarith
  · rintro ⟨rfl, rfl⟩
    exact f

/-- The four options of the drill on quotients. -/
noncomputable def limitOption : Fin 4 → ℝ := ![1, (1 + √5) / 2, 2, 3]

/-- Drill `dev.comb.genfun.solutions.recurrence-knows/ratio-in-the-long-run`. The sequence is
`2/3 · 2ⁿ + 1/3 · (-1)ⁿ`, no term is `0`, and the quotients tend to `2` and to no other option. They begin
with `1, 3, 5/3, 11/5, 21/11`. For any two initial values, the solution is `u · 2ⁿ + v · (-1)ⁿ` with
`u = (a₀ + a₁) / 3`, so the first part is missing exactly if `a₁ = -a₀`, and otherwise the quotients tend to
`2`. The second option belongs to the rule `aₙ = aₙ₋₁ + aₙ₋₂`. -/
theorem ratio_in_the_long_run :
    (∀ a : ℕ → ℝ, a 0 = 1 → a 1 = 1 → (∀ n, 2 ≤ n → a n = a (n - 1) + 2 * a (n - 2)) →
      (∀ n, a n = 2 / 3 * 2 ^ n + 1 / 3 * (-1) ^ n) ∧ (∀ n, a n ≠ 0) ∧
      Tendsto (fun n => a (n + 1) / a n) atTop (𝓝 2) ∧
      (∀ i, Tendsto (fun n => a (n + 1) / a n) atTop (𝓝 (limitOption i)) ↔ i = 2) ∧
      (∀ i : Fin 5, a (i + 1) / a i = ![1, 3, 5 / 3, 11 / 5, 21 / 11] i)) ∧
    (∃ a : ℕ → ℝ, a 0 = 1 ∧ a 1 = 1 ∧ ∀ n, 2 ≤ n → a n = a (n - 1) + 2 * a (n - 2)) ∧
    (∀ a : ℕ → ℝ, (∀ n, 2 ≤ n → a n = a (n - 1) + 2 * a (n - 2)) →
      (∀ n, a n = (a 0 + a 1) / 3 * 2 ^ n + (2 * a 0 - a 1) / 3 * (-1) ^ n) ∧
      ((a 0 + a 1) / 3 = 0 ↔ a 1 = -a 0) ∧
      (a 1 ≠ -a 0 → Tendsto (fun n => a (n + 1) / a n) atTop (𝓝 2))) ∧
    (∀ T : ℝ, T ^ 2 - T - 2 = 0 ↔ T = 2 ∨ T = -1) ∧
    FibRule (fun n => limitOption 1 ^ n) := by
  have same (a : ℕ → ℝ) : (∀ n, 2 ≤ n → a n = a (n - 1) + 2 * a (n - 2)) ↔ Rule 1 2 a := by
    simp [Rule]
  have sol (u v : ℝ) : Rule 1 2 fun n => u * 2 ^ n + v * (-1) ^ n := by
    rw [rule_iff]; intro n; ring
  have form (a : ℕ → ℝ) (h : ∀ n, 2 ≤ n → a n = a (n - 1) + 2 * a (n - 2)) :
      ∀ n, a n = (a 0 + a 1) / 3 * 2 ^ n + (2 * a 0 - a 1) / 3 * (-1) ^ n :=
    rule_ext ((same a).1 h) (sol _ _) (by ring) (by ring)
  have zero (x y : ℝ) : (x + y) / 3 = 0 ↔ y = -x :=
    ⟨fun h => by linarith, fun h => by rw [h]; ring⟩
  have lim (a : ℕ → ℝ) (h : ∀ n, 2 ≤ n → a n = a (n - 1) + 2 * a (n - 2)) (h' : a 1 ≠ -a 0) :
      Tendsto (fun n => a (n + 1) / a n) atTop (𝓝 2) := by
    have hu : (a 0 + a 1) / 3 ≠ 0 := fun k => h' ((zero _ _).1 k)
    have f := form a h
    generalize (a 0 + a 1) / 3 = u at hu f
    generalize (2 * a 0 - a 1) / 3 = v at f
    -- divide numerator and denominator by `2 ^ n`
    have t : Tendsto (fun n : ℕ => (-1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num [abs_div])
    have q := ((t.const_mul (-v)).const_add (2 * u)).div ((t.const_mul v).const_add u)
      (by simpa using hu)
    have e : (2 * u + -v * 0) / (u + v * 0) = 2 := by
      rw [mul_zero, mul_zero, add_zero, add_zero, mul_div_cancel_right₀ _ hu]
    rw [e] at q
    refine q.congr fun n => ?_
    have p : (2 : ℝ) ^ n ≠ 0 := by positivity
    have z : (-1 / 2 : ℝ) ^ n * 2 ^ n = (-1) ^ n := by rw [← mul_pow]; norm_num
    simp only [Pi.div_apply]
    rw [f, f, ← mul_div_mul_right _ _ p]
    congr 1
    · linear_combination (-v) * z
    · linear_combination v * z
  refine ⟨fun a h0 h1 h => ?_, ⟨fun n => 2 / 3 * 2 ^ n + 1 / 3 * (-1) ^ n, by norm_num, by norm_num,
    (same _).2 (sol _ _)⟩, fun a h => ⟨form a h, zero _ _, lim a h⟩, fun T => ?_, ?_⟩
  · have f (n : ℕ) : a n = 2 / 3 * 2 ^ n + 1 / 3 * (-1) ^ n := by
      rw [form a h n, h0, h1]; norm_num
    have l := lim a h (by rw [h0, h1]; norm_num)
    refine ⟨f, fun n => ?_, l, fun i => ⟨fun k => ?_, by rintro rfl; exact l⟩, fun i => ?_⟩
    · rw [f]
      have : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
      rcases neg_one_pow_eq_or ℝ n with e | e <;> rw [e] <;> linarith
    · have e := tendsto_nhds_unique k l
      have s : √5 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      fin_cases i
      · norm_num [limitOption] at e
      · simp [limitOption] at e
        linarith
      · rfl
      · norm_num [limitOption] at e
    · rw [f, f]
      fin_cases i <;> norm_num
  · rw [show T ^ 2 - T - 2 = (T - 2) * (T + 1) by ring, mul_eq_zero, sub_eq_zero,
      add_eq_zero_iff_eq_neg]
  · rw [fibRule_iff]
    intro n
    have s : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    simp only [limitOption, Matrix.cons_val_one, Matrix.cons_val_zero]
    linear_combination ((1 + √5) / 2) ^ n * s / 4

/-! ### Measure from another zero -/

/-- Drill `dev.comb.genfun.solutions.recurrence-knows/three-times-minus-four`. Only `p = 2` stays the same.
The distance from `2` is tripled at each step, whatever the beginning is. The conditions of the drill describe
exactly the sequence `2 + 3ⁿ`, and `a₅ = 245`. -/
theorem three_times_minus_four :
    (∀ p : ℝ, p = 3 * p - 4 ↔ p = 2) ∧
    (∀ a : ℕ → ℝ, a 0 = 3 → (∀ n, 1 ≤ n → a n = 3 * a (n - 1) - 4) → a 5 = 245) ∧
    (∀ a : ℕ → ℝ, (a 0 = 3 ∧ ∀ n, 1 ≤ n → a n = 3 * a (n - 1) - 4) ↔ ∀ n, a n = 2 + 3 ^ n) ∧
    (∀ a : ℕ → ℝ, (∀ n, 1 ≤ n → a n = 3 * a (n - 1) - 4) →
      ∀ n, 1 ≤ n → a n - 2 = 3 * (a (n - 1) - 2)) := by
  have all (a : ℕ → ℝ) :
      (a 0 = 3 ∧ ∀ n, 1 ≤ n → a n = 3 * a (n - 1) - 4) ↔ ∀ n, a n = 2 + 3 ^ n := by
    constructor
    · rintro ⟨h0, h⟩ n
      induction n with
      | zero => rw [h0]; norm_num
      | succ n ih =>
        rw [h (n + 1) (by omega), Nat.add_sub_cancel, ih]
        ring
    · intro h
      refine ⟨by rw [h]; norm_num, fun n hn => ?_⟩
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [Nat.add_sub_cancel, h, h]
      ring
  refine ⟨fun p => ⟨fun h => by linarith, by rintro rfl; norm_num⟩, fun a h0 h => ?_, all,
    fun a h n hn => by rw [h n hn]; ring⟩
  rw [(all a).1 ⟨h0, h⟩]
  norm_num

/-- The four rules with a constant on the right side. The first two begin at `n = 1`, the others at
`n = 2`. -/
def constantRule (a : ℕ → ℝ) : Fin 4 → Prop :=
  ![∀ n, 1 ≤ n → a n = a (n - 1) + 3, ∀ n, 1 ≤ n → a n = -a (n - 1) + 3,
    ∀ n, 2 ≤ n → a n = 2 * a (n - 1) - a (n - 2) + 1, ∀ n, 2 ≤ n → a n = a (n - 1) + a (n - 2) + 1]

/-- Drill `dev.comb.genfun.solutions.recurrence-knows/what-stands-still`. Exactly the rules `1` and `3` have a
constant solution, with the value `3/2` for rule `1` and `-1` for rule `3`. In general, for a linear
recurrence of any order with a constant `d ≠ 0` added on the right side, there is no constant solution exactly
if `1` is a root of the characteristic polynomial. For `d = 0` the sequence `0, 0, 0, …` is always one. -/
theorem what_stands_still :
    (∀ i, (∃ p : ℝ, constantRule (fun _ => p) i) ↔ i = 1 ∨ i = 3) ∧
    (∀ p : ℝ, constantRule (fun _ => p) 1 ↔ p = 3 / 2) ∧
    (∀ p : ℝ, constantRule (fun _ => p) 3 ↔ p = -1) ∧
    (∀ (r : ℕ) (c : Fin r → ℝ) (d : ℝ), d ≠ 0 →
      ((¬ ∃ p : ℝ, WithRightSide c (fun _ => d) fun _ => p) ↔ (charPoly c).IsRoot 1)) ∧
    (∀ (r : ℕ) (c : Fin r → ℝ), WithRightSide c (fun _ => 0) fun _ => 0) := by
  have always (k : ℕ) (P : Prop) : (∀ n, k ≤ n → P) ↔ P := ⟨fun h => h k le_rfl, fun h _ _ => h⟩
  have r1 (p : ℝ) : constantRule (fun _ => p) 1 ↔ p = 3 / 2 := by
    change (∀ n, 1 ≤ n → p = -p + 3) ↔ _
    rw [always]
    constructor <;> intro h <;> linarith
  have r3 (p : ℝ) : constantRule (fun _ => p) 3 ↔ p = -1 := by
    change (∀ n, 2 ≤ n → p = p + p + 1) ↔ _
    rw [always]
    constructor <;> intro h <;> linarith
  refine ⟨fun i => ⟨?_, ?_⟩, r1, r3, fun r c d hd => ?_, fun r c n _ => by simp⟩
  · rintro ⟨p, h⟩
    fin_cases i
    · have h : p = p + 3 := h 1 le_rfl
      linarith
    · simp
    · have h : p = 2 * p - p + 1 := h 2 le_rfl
      linarith
    · simp
  · rintro (rfl | rfl)
    · exact ⟨_, (r1 _).2 rfl⟩
    · exact ⟨_, (r3 _).2 rfl⟩
  · have e (p : ℝ) : (WithRightSide c (fun _ => d) fun _ => p) ↔ p = (∑ i, c i) * p + d := by
      rw [WithRightSide, always, Finset.sum_mul]
    simp only [e, root_iff, one_pow, mul_one]
    constructor
    · intro h
      by_contra k
      have k' : 1 - ∑ i, c i ≠ 0 := sub_ne_zero.2 k
      refine h ⟨d / (1 - ∑ i, c i), ?_⟩
      field_simp
      ring
    · rintro h ⟨p, hp⟩
      rw [← h] at hp
      exact hd (by linarith)

/-! ### Read the denominator -/

/-- The four formulas of the drill on a double root. -/
def formula : Fin 4 → ℕ → ℝ :=
  ![fun n => 2 ^ n, fun n => n * 2 ^ n, fun n => 2 * n, fun n => 2 ^ (n + 1) - 2]

/-- Drill `dev.comb.genfun.solutions.recurrence-knows/double-root`. The conditions of the drill describe
exactly the sequence `n · 2ⁿ`, and of the four formulas only option `1` holds for all `n`. Option `0` gives
`1` for `n = 0`; the options `2` and `3` give `4` and `6` for `n = 2`, where `a₂ = 8`. Every solution of the
rule is `(u + v n) 2ⁿ` with exactly one pair `u, v`, and all these sequences are solutions. -/
theorem double_root :
    (∀ a : ℕ → ℝ, (a 0 = 0 ∧ a 1 = 2 ∧ ∀ n, 2 ≤ n → a n = 4 * a (n - 1) - 4 * a (n - 2)) ↔
      ∀ n, a n = n * 2 ^ n) ∧
    (∀ a : ℕ → ℝ, a 0 = 0 → a 1 = 2 → (∀ n, 2 ≤ n → a n = 4 * a (n - 1) - 4 * a (n - 2)) →
      a 2 = 8 ∧ ∀ i, (∀ n, a n = formula i n) ↔ i = 1) ∧
    (formula 0 0 = 1 ∧ formula 2 2 = 4 ∧ formula 3 2 = 6) ∧
    (∀ a : ℕ → ℝ, (∀ n, 2 ≤ n → a n = 4 * a (n - 1) - 4 * a (n - 2)) ↔
      ∃! w : ℝ × ℝ, ∀ n, a n = (w.1 + w.2 * n) * 2 ^ n) ∧
    (∀ T : ℝ, T ^ 2 - 4 * T + 4 = (T - 2) ^ 2) := by
  have same (a : ℕ → ℝ) : (∀ n, 2 ≤ n → a n = 4 * a (n - 1) - 4 * a (n - 2)) ↔ Rule 4 (-4) a := by
    simp [Rule, sub_eq_add_neg]
  have sol (u v : ℝ) : Rule 4 (-4) fun n => (u + v * n) * 2 ^ n := by
    rw [rule_iff]; intro n; push_cast; ring
  have all (a : ℕ → ℝ) : (a 0 = 0 ∧ a 1 = 2 ∧ ∀ n, 2 ≤ n → a n = 4 * a (n - 1) - 4 * a (n - 2)) ↔
      ∀ n, a n = n * 2 ^ n := by
    have s : Rule 4 (-4) fun n => n * 2 ^ n := by simpa using sol 0 1
    rw [same]
    constructor
    · rintro ⟨h0, h1, h⟩
      exact rule_ext h s (by simp [h0]) (by simp [h1])
    · intro h
      exact ⟨by simp [h], by simp [h], by rwa [funext h]⟩
  have values : formula 0 0 = 1 ∧ formula 2 2 = 4 ∧ formula 3 2 = 6 := by
    norm_num [formula]
  refine ⟨all, fun a h0 h1 h => ?_, values, fun a => ?_, fun T => by ring⟩
  · have f := (all a).1 ⟨h0, h1, h⟩
    have h2 : a 2 = 8 := by rw [f]; norm_num
    refine ⟨h2, fun i => ⟨fun k => ?_, by rintro rfl; exact f⟩⟩
    obtain ⟨v0, v2, v3⟩ := values
    fin_cases i
    · have := (k 0).trans v0
      rw [h0] at this
      norm_num at this
    · rfl
    · have := (k 2).trans v2
      rw [h2] at this
      norm_num at this
    · have := (k 2).trans v3
      rw [h2] at this
      norm_num at this
  · rw [same]
    constructor
    · intro h
      refine ⟨(a 0, a 1 / 2 - a 0), rule_ext h (sol _ _) (by simp) (by simp), ?_⟩
      rintro ⟨u, v⟩ k
      have k0 := k 0
      have k1 := k 1
      norm_num at k0 k1
      ext
      · exact k0.symm
      · simp only
        linarith
    · rintro ⟨w, h, -⟩
      rw [funext h]
      exact sol _ _

section Series

open PowerSeries

/-- Drill `dev.comb.genfun.solutions.recurrence-knows/what-cancels`. There is exactly one series `F` with
`F (1 - X - 6X²) = 1 + 2X`. Its coefficients are `3ⁿ`, so `a₄ = 81`, and `1` is the smallest order `r ≥ 1` of
a homogeneous linear recurrence that they satisfy. The denominator factors, `F (1 - 3X) = 1`, and the
coefficients obey both rules of the explanation. -/
theorem what_cancels :
    (∃! F : ℝ⟦X⟧, F * (1 - X - 6 * X ^ 2) = 1 + 2 * X) ∧
    (∀ F : ℝ⟦X⟧, F * (1 - X - 6 * X ^ 2) = 1 + 2 * X →
      coeff 4 F = 81 ∧
      IsLeast {r | 1 ≤ r ∧ ∃ c : Fin r → ℝ, Homogeneous c fun n => coeff n F} 1 ∧
      F * (1 - 3 * X) = 1 ∧ (∀ n, coeff n F = 3 ^ n) ∧
      (∀ n, 2 ≤ n → coeff n F = coeff (n - 1) F + 6 * coeff (n - 2) F) ∧
      (∀ n, 1 ≤ n → coeff n F = 3 * coeff (n - 1) F)) ∧
    (1 - X - 6 * X ^ 2 : ℝ⟦X⟧) = (1 - 3 * X) * (1 + 2 * X) := by
  have factor : (1 - X - 6 * X ^ 2 : ℝ⟦X⟧) = (1 - 3 * X) * (1 + 2 * X) := by ring
  have ne : (1 + 2 * X : ℝ⟦X⟧) ≠ 0 := fun h => by
    have := congrArg constantCoeff h
    simp at this
  have geo : (mk fun n => (3 : ℝ) ^ n) * (1 - 3 * X) = 1 := by
    ext n
    rw [show (mk fun n => (3 : ℝ) ^ n) * (1 - 3 * X) =
      (mk fun n => (3 : ℝ) ^ n) - C 3 * ((mk fun n => (3 : ℝ) ^ n) * X) by
        rw [show (C 3 : ℝ⟦X⟧) = 3 from map_ofNat _ 3]; ring]
    rcases n with _ | n
    · simp
    · rw [map_sub, coeff_C_mul, coeff_succ_mul_X, coeff_mk, coeff_mk, coeff_one,
        ite_eq_right (by omega)]
      ring
  have cancel (F : ℝ⟦X⟧) (h : F * (1 - X - 6 * X ^ 2) = 1 + 2 * X) : F * (1 - 3 * X) = 1 := by
    apply mul_right_cancel₀ ne
    rw [one_mul, mul_assoc, ← factor, h]
  have eq (F : ℝ⟦X⟧) (h : F * (1 - X - 6 * X ^ 2) = 1 + 2 * X) : F = mk fun n => (3 : ℝ) ^ n := by
    linear_combination (mk fun n => (3 : ℝ) ^ n) * cancel F h - F * geo
  refine ⟨⟨mk fun n => (3 : ℝ) ^ n, by linear_combination (1 + 2 * X) * geo, eq⟩, fun F h => ?_,
    factor⟩
  have f (n : ℕ) : coeff n F = 3 ^ n := by rw [eq F h, coeff_mk]
  have short (n : ℕ) (hn : 1 ≤ n) : coeff n F = 3 * coeff (n - 1) F := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [Nat.add_sub_cancel, f, f, pow_succ']
  refine ⟨by rw [f]; norm_num, ⟨⟨le_rfl, fun _ => 3, fun n hn => ?_⟩, fun r hr => hr.1⟩,
    cancel F h, f, fun n hn => ?_, short⟩
  · simpa using short n hn
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [show m + 2 - 1 = m + 1 by omega, Nat.add_sub_cancel, f, f, f]
    ring

end Series

end Arche.Drills.Items.RecurrenceKnows
