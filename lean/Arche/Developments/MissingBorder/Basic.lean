import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Arche.Developments.MissingBorder

/-!
The step of `dev.ana.line.supremum.the-missing-border`, for any number `a > 1` in the place of 2, in
any ordered field, and the argument that moves a least upper bound with it.
-/

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The step `r' = a(r + 1)/(r + a)`. For `a = 2` it is `(2r + 2)/(r + 2)`, for `a = 3` it is
`(3r + 3)/(r + 3)`. -/
def step (a r : K) : K := a * (r + 1) / (r + a)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem step_two (r : K) : step 2 r = (2 * r + 2) / (r + 2) := by
  unfold step; ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem step_three (r : K) : step 3 r = (3 * r + 3) / (r + 3) := by
  unfold step; ring

section
variable {a r : K} (ha : 1 < a) (hr : 0 < r)
include ha hr

theorem step_sub : step a r - r = (a - r ^ 2) / (r + a) := by
  have : r + a ≠ 0 := by linarith
  unfold step; field_simp; ring

theorem step_sq_sub : step a r ^ 2 - a = a * (a - 1) * (r ^ 2 - a) / (r + a) ^ 2 := by
  have : r + a ≠ 0 := by linarith
  unfold step; field_simp; ring

theorem step_pos : 0 < step a r := by
  have : 0 < a := by linarith
  unfold step; positivity

/-- For `a > 1` and `r > 0` with `r² < a` the step goes up, and its square stays below `a`. -/
theorem step_up (h : r ^ 2 < a) : r < step a r ∧ step a r ^ 2 < a := by
  have p : 0 < r + a := by linarith
  have q : 0 < a * (a - 1) := mul_pos (by linarith) (by linarith)
  refine ⟨sub_pos.1 ?_, sub_neg.1 ?_⟩
  · rw [step_sub ha hr]; exact div_pos (by linarith) p
  · rw [step_sq_sub ha hr]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg q (by linarith)) (by positivity)

/-- For `a > 1` and `r > 0` with `r² > a` the step goes down, and its square stays above `a`. -/
theorem step_down (h : a < r ^ 2) : step a r < r ∧ a < step a r ^ 2 := by
  have p : 0 < r + a := by linarith
  have q : 0 < a * (a - 1) := mul_pos (by linarith) (by linarith)
  refine ⟨sub_neg.1 ?_, sub_pos.1 ?_⟩
  · rw [step_sub ha hr]; exact div_neg_of_neg_of_pos (by linarith) p
  · rw [step_sq_sub ha hr]
    exact div_pos (mul_pos q (by linarith)) (by positivity)

end

/-- The positive numbers whose square is less than `a`. -/
def lower (a : K) : Set K := {x | 0 < x ∧ x ^ 2 < a}

theorem one_mem_lower {a : K} (ha : 1 < a) : (1 : K) ∈ lower a := ⟨one_pos, by simpa using ha⟩

/-- A positive number whose square is at least `a` is an upper bound of `lower a`. -/
theorem upper_bound {a b : K} (hb : 0 < b) (h : a ≤ b ^ 2) : b ∈ upperBounds (lower a) :=
  fun _ hx => (lt_of_pow_lt_pow_left₀ 2 hb.le (hx.2.trans_le h)).le

/-- Moving the bound, for `a > 1`: a least upper bound of `lower a` has the square `a`. If `s² < a`, the step
from `s` leads to an element of the set above `s`. If `s² > a`, it leads to a smaller upper
bound. -/
theorem sq_of_isLUB {a s : K} (ha : 1 < a) (h : IsLUB (lower a) s) : s ^ 2 = a := by
  have hs : 0 < s := one_pos.trans_le (h.1 (one_mem_lower ha))
  rcases lt_trichotomy (s ^ 2) a with l | e | g
  · obtain ⟨u, v⟩ := step_up ha hs l
    exact absurd (h.1 ⟨step_pos ha hs, v⟩) (not_le.2 u)
  · exact e
  · obtain ⟨u, v⟩ := step_down ha hs g
    exact absurd (h.2 (upper_bound (step_pos ha hs) v.le)) (not_le.2 u)

/-- Cutting two squares from a sheet of `P` by `Q` on the border leaves a smaller sheet of
`2Q - P` by `P - Q` on the border, again with positive whole sides. -/
theorem cut {P Q : ℤ} (hP : 0 < P) (hQ : 0 < Q) (h : P ^ 2 = 2 * Q ^ 2) :
    (Q < P ∧ P < 2 * Q) ∧ 0 < 2 * Q - P ∧ 0 < P - Q ∧
      (2 * Q - P) ^ 2 = 2 * (P - Q) ^ 2 ∧ P - Q < Q := by
  have a : Q < P := by nlinarith
  have b : P < 2 * Q := by nlinarith
  exact ⟨⟨a, b⟩, by linarith, by linarith, by linarith, by linarith⟩

/-- No sheet with whole sides stands on the border: the short side cannot become smaller for
ever. -/
theorem no_sheet : ∀ n : ℕ, ∀ P Q : ℤ, Q.toNat = n → 0 < P → 0 < Q → P ^ 2 ≠ 2 * Q ^ 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro P Q hn hP hQ h
    obtain ⟨-, p, q, e, l⟩ := cut hP hQ h
    exact ih (P - Q).toNat (by omega) _ _ rfl p q e

/-- No fraction has the square 2. -/
theorem no_fraction (r : ℚ) : r ^ 2 ≠ 2 := by
  intro h
  have d : (0 : ℚ) < r.den := by exact_mod_cast r.pos
  have e : (r.num : ℚ) ^ 2 = 2 * (r.den : ℚ) ^ 2 := by
    rw [← h, ← mul_pow, Rat.mul_den_eq_num]
  have e' : r.num ^ 2 = 2 * (r.den : ℤ) ^ 2 := by exact_mod_cast e
  have n : r.num ≠ 0 := by
    intro z
    rw [z] at e'
    have : (0 : ℤ) < r.den := by exact_mod_cast r.pos
    nlinarith
  exact no_sheet _ |r.num| r.den rfl (abs_pos.2 n) (by exact_mod_cast r.pos) (by rw [sq_abs, e'])

end Arche.Developments.MissingBorder
