import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-!
Counting the marks of a table by rows and by columns, and the two averages of a ball.
-/

namespace Arche.Lessons.First.W9Counting.Table

open Finset

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- `r(x)`: the number of `y ∈ Y` with `(x, y) ∈ R`. -/
def row (Y : Finset β) (R : Finset (α × β)) (x : α) : ℕ := #{y ∈ Y | (x, y) ∈ R}

/-- `c(y)`: the number of `x ∈ X` with `(x, y) ∈ R`. -/
def col (X : Finset α) (R : Finset (α × β)) (y : β) : ℕ := #{x ∈ X | (x, y) ∈ R}

variable {X : Finset α} {Y : Finset β} {R : Finset (α × β)}

/-- The fibre of `R → X` over `x` is `{x} × {y : (x, y) ∈ R}`. -/
lemma fibre_row (hR : R ⊆ X ×ˢ Y) (x : α) :
    {p ∈ R | p.1 = x} = {x} ×ˢ {y ∈ Y | (x, y) ∈ R} := by
  ext ⟨a, b⟩
  simp only [mem_filter, mem_product, mem_singleton]
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨rfl, (mem_product.mp (hR h)).2, h⟩
  · rintro ⟨rfl, -, h⟩
    exact ⟨h, rfl⟩

/-- The fibre of `R → Y` over `y` is `{x : (x, y) ∈ R} × {y}`. -/
lemma fibre_col (hR : R ⊆ X ×ˢ Y) (y : β) :
    {p ∈ R | p.2 = y} = {x ∈ X | (x, y) ∈ R} ×ˢ {y} := by
  ext ⟨a, b⟩
  simp only [mem_filter, mem_product, mem_singleton]
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨⟨(mem_product.mp (hR h)).1, h⟩, rfl⟩
  · rintro ⟨⟨-, h⟩, rfl⟩
    exact ⟨h, rfl⟩

/-- Step 1, the rows: the fibres of `R → X` add up to `R`. -/
lemma sum_row (hR : R ⊆ X ×ˢ Y) : ∑ x ∈ X, row Y R x = #R := by
  have maps : ∀ p ∈ R, p.1 ∈ X := fun p hp => (mem_product.mp (hR hp)).1
  rw [card_eq_sum_card_fiberwise maps]
  refine sum_congr rfl fun x _ => ?_
  rw [fibre_row hR, card_product, card_singleton, one_mul, row]

/-- Step 1, the columns: the fibres of `R → Y` add up to `R`. -/
lemma sum_col (hR : R ⊆ X ×ˢ Y) : ∑ y ∈ Y, col X R y = #R := by
  have maps : ∀ p ∈ R, p.2 ∈ Y := fun p hp => (mem_product.mp (hR hp)).2
  rw [card_eq_sum_card_fiberwise maps]
  refine sum_congr rfl fun y _ => ?_
  rw [fibre_col hR, card_product, card_singleton, mul_one, col]

/-- `comb.tally.double-count.proof`. (a) The rows and the columns both add up to the number of
marks. (b) A lower bound for the rows and an upper bound for the columns. (c) Some column reaches
the average from above and some column from below. -/
theorem doubleCount (hR : R ⊆ X ×ˢ Y) :
    (∑ x ∈ X, row Y R x = #R ∧ #R = ∑ y ∈ Y, col X R y) ∧
    (∀ a b : ℕ, (∀ x ∈ X, a ≤ row Y R x) → (∀ y ∈ Y, col X R y ≤ b) → a * #X ≤ b * #Y) ∧
    (Y.Nonempty → ∃ y ∈ Y, ∃ y' ∈ Y,
      (#R : ℚ) / #Y ≤ col X R y ∧ (col X R y' : ℚ) ≤ (#R : ℚ) / #Y) := by
  have s1 : ∑ x ∈ X, row Y R x = #R ∧ #R = ∑ y ∈ Y, col X R y := ⟨sum_row hR, (sum_col hR).symm⟩
  refine ⟨s1, ?_, ?_⟩
  · -- Step 2.
    intro a b ha hb
    calc a * #X = ∑ _x ∈ X, a := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ X, row Y R x := sum_le_sum ha
      _ = ∑ y ∈ Y, col X R y := s1.1.trans s1.2
      _ ≤ ∑ _y ∈ Y, b := sum_le_sum hb
      _ = b * #Y := by rw [sum_const, smul_eq_mul, mul_comm]
  · -- Step 3.
    intro hY
    have pos : (#Y : ℚ) ≠ 0 := by exact_mod_cast hY.card_pos.ne'
    have total : ∑ y ∈ Y, (col X R y : ℚ) = #R := by exact_mod_cast s1.2.symm
    have const : ∑ _y ∈ Y, (#R : ℚ) / #Y = #R := by
      rw [sum_const, nsmul_eq_mul, mul_div_cancel₀ _ pos]
    have above : ∃ y ∈ Y, (#R : ℚ) / #Y ≤ col X R y := by
      by_contra! small
      have := sum_lt_sum_of_nonempty hY small
      rw [total, const] at this
      exact lt_irrefl _ this
    have below : ∃ y ∈ Y, (col X R y : ℚ) ≤ (#R : ℚ) / #Y := by
      by_contra! large
      have := sum_lt_sum_of_nonempty hY large
      rw [total, const] at this
      exact lt_irrefl _ this
    obtain ⟨y, hy, h⟩ := above
    obtain ⟨y', hy', h'⟩ := below
    exact ⟨y, hy, y', hy', h, h'⟩

/-! ### The ball -/

/-- The average of the numbers `f i` over a finite set. -/
def average {ι : Type*} (s : Finset ι) (f : ι → ℕ) : ℚ := (∑ i ∈ s, (f i : ℚ)) / #s

/-- The two averages are `M / m` and `M / n`. -/
lemma averages (hR : R ⊆ X ×ˢ Y) :
    average X (row Y R) = (#R : ℚ) / #X ∧ average Y (col X R) = (#R : ℚ) / #Y := by
  obtain ⟨⟨h, h'⟩, -⟩ := doubleCount hR
  constructor
  · rw [average, ← h, Nat.cast_sum]
  · rw [average, h', Nat.cast_sum]

/-- A table with 100 rows and 175 columns: 25 groups of four leaders and seven followers. -/
def groups : Finset (ℕ × ℕ) := {p ∈ range 100 ×ˢ range 175 | p.1 / 4 = p.2 / 7}

lemma groups_row {x : ℕ} (hx : x ∈ range 100) : row (range 175) groups x = 7 := by
  have : {y ∈ range 175 | (x, y) ∈ groups} = Ico (7 * (x / 4)) (7 * (x / 4) + 7) := by
    ext y
    simp only [groups, mem_filter, mem_product, mem_range, mem_Ico] at hx ⊢
    omega
  rw [row, this, Nat.card_Ico]
  omega

lemma groups_col {y : ℕ} (hy : y ∈ range 175) : col (range 100) groups y = 4 := by
  have : {x ∈ range 100 | (x, y) ∈ groups} = Ico (4 * (y / 7)) (4 * (y / 7) + 4) := by
    ext x
    simp only [groups, mem_filter, mem_product, mem_range, mem_Ico] at hy ⊢
    omega
  rw [col, this, Nat.card_Ico]
  omega

/-- `comb.tally.eg-ball`. Leaders are the rows, followers the columns, and the pairs that danced
together the marks.
(1) For two groups of 100 the true averages are equal.
(2) Reported numbers `f`, `g` with the averages 7 and 4 have the sums 700 and 400, and somebody's
number is not the true one.
(3) For groups of any sizes `m, n ≥ 1` the averages are `M / m` and `M / n`, and their quotient is
`n / m` if anybody danced.
(4) With 100 leaders and 175 followers the averages 7 and 4 do occur. -/
theorem ball :
    (∀ (X : Finset α) (Y : Finset β) (R : Finset (α × β)), R ⊆ X ×ˢ Y → #X = 100 → #Y = 100 →
      average X (row Y R) = average Y (col X R) ∧
      ∀ (f : α → ℕ) (g : β → ℕ), average X f = 7 → average Y g = 4 →
        ∑ x ∈ X, f x = 700 ∧ ∑ y ∈ Y, g y = 400 ∧
        ((∃ x ∈ X, f x ≠ row Y R x) ∨ ∃ y ∈ Y, g y ≠ col X R y)) ∧
    (∀ (X : Finset α) (Y : Finset β) (R : Finset (α × β)), R ⊆ X ×ˢ Y → 1 ≤ #X → 1 ≤ #Y →
      average X (row Y R) = (#R : ℚ) / #X ∧ average Y (col X R) = (#R : ℚ) / #Y ∧
      (R.Nonempty → average X (row Y R) / average Y (col X R) = (#Y : ℚ) / #X)) ∧
    (∃ (X Y : Finset ℕ) (R : Finset (ℕ × ℕ)), R ⊆ X ×ˢ Y ∧ #X = 100 ∧ #Y = 175 ∧
      average X (row Y R) = 7 ∧ average Y (col X R) = 4) := by
  refine ⟨?_, ?_, ?_⟩
  · intro X Y R hR hX hY
    obtain ⟨⟨rows, cols⟩, -⟩ := doubleCount hR
    refine ⟨by rw [(averages hR).1, (averages hR).2, hX, hY], ?_⟩
    intro f g hf hg
    have sf : ∑ x ∈ X, f x = 700 := by
      rw [average, hX, div_eq_iff (by norm_num)] at hf
      have : ((∑ x ∈ X, f x : ℕ) : ℚ) = (700 : ℕ) := by push_cast; rw [hf]; norm_num
      exact_mod_cast this
    have sg : ∑ y ∈ Y, g y = 400 := by
      rw [average, hY, div_eq_iff (by norm_num)] at hg
      have : ((∑ y ∈ Y, g y : ℕ) : ℚ) = (400 : ℕ) := by push_cast; rw [hg]; norm_num
      exact_mod_cast this
    refine ⟨sf, sg, ?_⟩
    by_contra! true_
    have e : ∑ x ∈ X, f x = #R := (sum_congr rfl true_.1).trans rows
    have e' : ∑ y ∈ Y, g y = #R := (sum_congr rfl true_.2).trans cols.symm
    omega
  · intro X Y R hR hX hY
    obtain ⟨h, h'⟩ := averages hR
    refine ⟨h, h', fun danced => ?_⟩
    have x0 : (#X : ℚ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hX)
    have y0 : (#Y : ℚ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hY)
    have r0 : (#R : ℚ) ≠ 0 := by exact_mod_cast danced.card_pos.ne'
    rw [h, h']
    field_simp
  · refine ⟨range 100, range 175, groups, filter_subset _ _, card_range _, card_range _, ?_, ?_⟩
    · rw [average, sum_congr rfl fun x hx => by rw [groups_row hx]]
      norm_num
    · rw [average, sum_congr rfl fun y hy => by rw [groups_col hy]]
      norm_num

end Arche.Lessons.First.W9Counting.Table
