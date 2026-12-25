import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

set_option autoImplicit false

namespace Arche.Developments.SameFactor.Claim7

/-!
Certificate for the claim `m7` of `dev.lin.det.maps.same-factor`, stated in the problem
"Near the root of two".
-/

/-- The number `N(a, b) = a² - 2b²`. -/
def N (p : ℤ × ℤ) : ℤ := p.1 ^ 2 - 2 * p.2 ^ 2

/-- The pairs `(a_k, b_k)`: the first is `(1, 0)`, and after `(a, b)` comes `(a + 2b, a + b)`. -/
def pair : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | k + 1 => ((pair k).1 + 2 * (pair k).2, (pair k).1 + (pair k).2)

/-- The pair belongs to the power of `1 + √2`. -/
theorem pow_eq (k : ℕ) : (1 + √2) ^ k = ((pair k).1 : ℝ) + (pair k).2 * √2 := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  induction k with
  | zero => simp [pair]
  | succ k ih =>
    rw [pow_succ, ih]
    simp only [pair]
    push_cast
    linear_combination ((pair k).2 : ℝ) * h2

/-- Integers `a`, `b` are determined by the number `a + b√2`. -/
theorem coords {a b c d : ℤ} (h : (a : ℝ) + b * √2 = c + d * √2) : a = c ∧ b = d := by
  have hb : b = d := by
    by_contra hne
    have hne' : ((b : ℝ) - d) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hne)
    refine irrational_sqrt_two ⟨((c - a : ℤ) : ℚ) / ((b - d : ℤ) : ℚ), ?_⟩
    push_cast
    rw [div_eq_iff hne']
    linear_combination -h
  subst hb
  exact ⟨by exact_mod_cast add_right_cancel h, rfl⟩

theorem signs (k : ℕ) : 0 < (pair k).1 ∧ 0 ≤ (pair k).2 := by
  induction k with
  | zero => simp [pair]
  | succ k ih =>
    simp only [pair]
    omega

/-- The second entries grow. -/
theorem strictMono : StrictMono fun k => (pair k).2 := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  have := (signs k).1
  simp only [pair]
  omega

theorem norm_pair (k : ℕ) : N (pair k) = (-1) ^ k := by
  induction k with
  | zero => simp [pair, N]
  | succ k ih =>
    rw [pow_succ, ← ih]
    simp only [N, pair]
    ring

/-- The distance from `√2`. -/
theorem near {a b : ℤ} (ha : 0 < a) (hb : 0 < b) (h : N (a, b) = 1 ∨ N (a, b) = -1) :
    |(a : ℝ) / b - √2| = 1 / (b * (a + b * √2)) ∧
      1 / ((b : ℝ) * (a + b * √2)) < 1 / (b : ℝ) ^ 2 := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h1 : 1 < √2 := by
    rw [Real.lt_sqrt] <;> norm_num
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hs : (0 : ℝ) < a + b * √2 := by positivity
  have e : (a : ℝ) / b - √2 = ((N (a, b) : ℤ) : ℝ) / (b * (a + b * √2)) := by
    rw [eq_div_iff (by positivity)]
    simp only [N]
    push_cast
    field_simp
    linear_combination -(b : ℝ) ^ 2 * h2
  constructor
  · rw [e, abs_div, abs_of_pos (mul_pos hb' hs)]
    rcases h with h | h <;> rw [h] <;> simp
  · refine one_div_lt_one_div_of_lt (by positivity) ?_
    rw [pow_two]
    refine mul_lt_mul_of_pos_left ?_ hb'
    nlinarith

/-- The claim `m7`. -/
theorem certificate :
    -- `pair k` is the only pair of integers `a`, `b` with `(1 + √2) ^ k = a + b√2`
    (∀ (k : ℕ) (a b : ℤ), (1 + √2) ^ k = (a : ℝ) + b * √2 ↔ (a, b) = pair k) ∧
    -- positive for `k ≥ 1`
    (∀ k, 1 ≤ k → 0 < (pair k).1 ∧ 0 < (pair k).2) ∧
    -- the next pair
    (∀ k, pair (k + 1) = ((pair k).1 + 2 * (pair k).2, (pair k).1 + (pair k).2)) ∧
    -- the value of `N`
    (∀ k, N (pair k) = (-1) ^ k) ∧
    -- the pairs are all different
    Function.Injective pair ∧
    -- the first five
    (pair 1 = (1, 1) ∧ pair 2 = (3, 2) ∧ pair 3 = (7, 5) ∧ pair 4 = (17, 12) ∧
      pair 5 = (41, 29)) ∧
    -- the distance from `√2`
    (∀ a b : ℤ, 0 < a → 0 < b → (a ^ 2 - 2 * b ^ 2 = 1 ∨ a ^ 2 - 2 * b ^ 2 = -1) →
      |(a : ℝ) / b - √2| = 1 / (b * (a + b * √2)) ∧
        1 / ((b : ℝ) * (a + b * √2)) < 1 / (b : ℝ) ^ 2) := by
  refine ⟨fun k a b => ⟨fun h => ?_, fun h => ?_⟩, fun k hk => ⟨(signs k).1, ?_⟩, fun _ => rfl,
    norm_pair, fun j k h => strictMono.injective (congrArg Prod.snd h), by decide,
    fun a b ha hb h => near ha hb h⟩
  · rw [pow_eq] at h
    obtain ⟨h1, h2⟩ := coords h
    exact Prod.ext h1.symm h2.symm
  · rw [pow_eq, ← h]
  · exact strictMono (show 0 < k by omega)

end Arche.Developments.SameFactor.Claim7
