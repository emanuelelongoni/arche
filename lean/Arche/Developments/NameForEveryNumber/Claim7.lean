import Arche.Lessons.First.W8Digits.Order

set_option autoImplicit false

namespace Arche.Developments.NameForEveryNumber.Claim7

/-!
Certificate for the claim `m7` of `dev.nt.approx.convergents.name-for-every-number`, stated in the
section "Which number is larger?" and in its picture. The digit `a_k` of `x` is `a x k`; see
`Common.lean`.
-/

open Arche.Lessons.Approximation.ContinuedFraction (a t irr gap)
open Arche.Lessons.First.W8Digits.Order (golden_digits false_order)

/-- The second digit of a number with the first digit `1` is the integer `d ≥ 1` exactly for the
numbers between `1 + 1/(d + 1)` and `1 + 1/d`. -/
lemma second {x : ℝ} (h : Irrational x) (h0 : a x 0 = 1) (d : ℤ) (hd : 1 ≤ d) :
    a x 1 = d ↔ x ∈ Set.Ioo (1 + 1 / (d + 1) : ℝ) (1 + 1 / d) := by
  have D : (0 : ℝ) < d := by exact_mod_cast hd
  have g : (0 : ℝ) < x - 1 := by
    have := gap h 0
    rw [h0] at this
    change ((1 : ℤ) : ℝ) < x at this
    push_cast at this
    linarith
  have T : t x 1 = 1 / (x - 1) := by
    change 1 / (x - (a x 0 : ℝ)) = _
    rw [h0, Int.cast_one]
  have ne := (irr h 1).ne_int d
  have key : a x 1 = d ↔ (d : ℝ) < t x 1 ∧ t x 1 < d + 1 := by
    rw [a, Int.floor_eq_iff]
    exact ⟨fun ⟨h1, h2⟩ => ⟨lt_of_le_of_ne h1 ne.symm, h2⟩, fun ⟨h1, h2⟩ => ⟨h1.le, h2⟩⟩
  rw [key, T, Set.mem_Ioo, lt_div_iff₀ g, div_lt_iff₀ g, ← lt_sub_iff_add_lt',
    ← sub_lt_iff_lt_add', div_lt_iff₀ (by positivity), lt_div_iff₀ D]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The third digit of a number with the first digits `1, 2` is the integer `d ≥ 1` exactly for the
numbers between `1 + d/(2d + 1)` and `1 + (d + 1)/(2d + 3)`. -/
lemma third {x : ℝ} (h : Irrational x) (h0 : a x 0 = 1) (h1 : a x 1 = 2) (d : ℤ) (hd : 1 ≤ d) :
    a x 2 = d ↔ x ∈ Set.Ioo (1 + d / (2 * d + 1) : ℝ) (1 + (d + 1) / (2 * d + 3)) := by
  have D : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨l, u⟩ := (second h h0 2 (by norm_num)).mp h1
  push_cast at l u
  have g : (0 : ℝ) < x - 1 := by linarith
  have g' : (0 : ℝ) < 3 - 2 * x := by linarith
  have T : t x 2 = (x - 1) / (3 - 2 * x) := by
    change 1 / (1 / (x - (a x 0 : ℝ)) - (a x 1 : ℝ)) = _
    rw [h0, h1]
    push_cast
    rw [show 1 / (x - 1) - 2 = (3 - 2 * x) / (x - 1) by field_simp; ring, one_div_div]
  have ne := (irr h 2).ne_int d
  have key : a x 2 = d ↔ (d : ℝ) < t x 2 ∧ t x 2 < d + 1 := by
    rw [a, Int.floor_eq_iff]
    exact ⟨fun ⟨h1, h2⟩ => ⟨lt_of_le_of_ne h1 ne.symm, h2⟩, fun ⟨h1, h2⟩ => ⟨h1.le, h2⟩⟩
  rw [key, T, Set.mem_Ioo, lt_div_iff₀ g', div_lt_iff₀ g', ← lt_sub_iff_add_lt',
    ← sub_lt_iff_lt_add', div_lt_iff₀ (by positivity), lt_div_iff₀ (by positivity)]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The claim `m7`. -/
theorem certificate :
    -- √2 is smaller than the golden number, though none of its digits is smaller
    (√2 < (1 + √5) / 2 ∧ ∀ k, a ((1 + √5) / 2) k ≤ a √2 k) ∧
    -- the first digit of an irrational number between 1 and 3
    (∀ x : ℝ, Irrational x → 1 < x → x < 3 → (x < 2 → a x 0 = 1) ∧ (2 < x → a x 0 = 2)) ∧
    -- the second digit, if the first one is 1
    (∀ x : ℝ, Irrational x → a x 0 = 1 →
      (a x 1 = 1 ↔ x ∈ Set.Ioo (3 / 2 : ℝ) 2) ∧
      (a x 1 = 2 ↔ x ∈ Set.Ioo (4 / 3 : ℝ) (3 / 2)) ∧
      (a x 1 = 3 ↔ x ∈ Set.Ioo (5 / 4 : ℝ) (4 / 3))) ∧
    -- the third digit, if the first two are 1, 2
    (∀ x : ℝ, Irrational x → a x 0 = 1 → a x 1 = 2 →
      (a x 2 = 1 ↔ x ∈ Set.Ioo (4 / 3 : ℝ) (7 / 5)) ∧
      (a x 2 = 2 ↔ x ∈ Set.Ioo (7 / 5 : ℝ) (10 / 7)) ∧
      (a x 2 = 3 ↔ x ∈ Set.Ioo (10 / 7 : ℝ) (13 / 9))) := by
  obtain ⟨le, -, r2, g⟩ := false_order.2.2.2.1
  refine ⟨⟨r2.trans g, le⟩, fun x _ h1 h3 => ⟨fun h2 => ?_, fun h2 => ?_⟩, fun x h h0 => ?_,
    fun x h h0 h1 => ?_⟩
  · exact Int.floor_eq_iff.mpr ⟨by push_cast; exact h1.le, by push_cast; change x < _; linarith⟩
  · exact Int.floor_eq_iff.mpr ⟨by push_cast; exact h2.le, by push_cast; change x < _; linarith⟩
  · have s := second h h0
    refine ⟨(s 1 (by norm_num)).trans ?_, (s 2 (by norm_num)).trans ?_,
      (s 3 (by norm_num)).trans ?_⟩ <;> norm_num
  · have s := third h h0 h1
    refine ⟨(s 1 (by norm_num)).trans ?_, (s 2 (by norm_num)).trans ?_,
      (s 3 (by norm_num)).trans ?_⟩ <;> norm_num

end Arche.Developments.NameForEveryNumber.Claim7
