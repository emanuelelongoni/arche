import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.TwoWays.Claim4

open Finset

/-!
Certificate for the claim `m4` of `dev.comb.tally.double-count.two-ways`, stated in the section "When
the table does not end".

`∑ᶠ` is the sum of a family in which only finitely many terms are not `0`. That this is so for every
row and every column is part of the statement.
-/

/-- The table: `1` on the diagonal, `-1` just to the right of it, and `0` everywhere else. -/
def a (r c : ℕ) : ℤ := if r = c then 1 else if c = r + 1 then -1 else 0

lemma row_sum {r : ℕ} {s : Finset ℕ} (h0 : r ∈ s) (h1 : r + 1 ∈ s) : ∑ c ∈ s, a r c = 0 := by
  have : ∀ c, a r c = (if r = c then 1 else 0) + if r + 1 = c then -1 else 0 := by
    intro c; unfold a; split_ifs <;> omega
  simp [this, sum_add_distrib, h0, h1]

lemma last_row {n : ℕ} : ∑ c ∈ range (n + 1), a n c = 1 := by
  have : ∀ c ∈ range (n + 1), a n c = if n = c then 1 else 0 := by
    intro c hc; have := mem_range.1 hc; unfold a; split_ifs <;> omega
  simp [sum_congr rfl this]

lemma first_col {s : Finset ℕ} (h0 : 0 ∈ s) : ∑ r ∈ s, a r 0 = 1 := by
  have : ∀ r, a r 0 = if r = 0 then 1 else 0 := by
    intro r; unfold a; split_ifs <;> omega
  simp [this, h0]

lemma other_col {c : ℕ} {s : Finset ℕ} (h0 : c ∈ s) (h1 : c + 1 ∈ s) :
    ∑ r ∈ s, a r (c + 1) = 0 := by
  have : ∀ r, a r (c + 1) = (if r = c + 1 then 1 else 0) + if r = c then -1 else 0 := by
    intro r; unfold a; split_ifs <;> omega
  simp [this, sum_add_distrib, h0, h1]

lemma row_support (r : ℕ) : (Function.support fun c => a r c) ⊆ ↑(range (r + 2)) := by
  intro c hc
  by_contra h
  apply hc
  simp only [coe_range, Set.mem_Iio] at h
  show a r c = 0
  unfold a; split_ifs <;> omega

lemma col_support (c : ℕ) : (Function.support fun r => a r c) ⊆ ↑(range (c + 1)) := by
  intro r hr
  by_contra h
  apply hr
  simp only [coe_range, Set.mem_Iio] at h
  show a r c = 0
  unfold a; split_ifs <;> omega

/-- The claim `m4`. -/
theorem certificate :
    -- in every row and every column only finitely many entries are not 0
    ((∀ r, {c | a r c ≠ 0}.Finite) ∧ ∀ c, {r | a r c ≠ 0}.Finite) ∧
    -- every row has the sum 0, the first column the sum 1, every other column the sum 0
    ((∀ r, ∑ᶠ c, a r c = 0) ∧ ∑ᶠ r, a r 0 = 1 ∧ ∀ c, 1 ≤ c → ∑ᶠ r, a r c = 0) ∧
    -- all rows together give 0, all columns together give 1
    (∑ᶠ r, ∑ᶠ c, a r c = 0 ∧ ∑ᶠ c, ∑ᶠ r, a r c = 1) ∧
    -- the first `n` rows and `n` columns
    (∀ n, 1 ≤ n →
      (∀ r < n - 1, ∑ c ∈ range n, a r c = 0) ∧ ∑ c ∈ range n, a (n - 1) c = 1 ∧
      ∑ r ∈ range n, a r 0 = 1 ∧ (∀ c, 1 ≤ c → c < n → ∑ r ∈ range n, a r c = 0) ∧
      ∑ r ∈ range n, ∑ c ∈ range n, a r c = 1 ∧
      ∑ c ∈ range n, ∑ r ∈ range n, a r c = 1) := by
  have hr : ∀ r, ∑ᶠ c, a r c = 0 := fun r => by
    rw [finsum_eq_sum_of_support_subset _ (row_support r)]
    exact row_sum (by simp) (by simp)
  have h0 : ∑ᶠ r, a r 0 = 1 := by
    rw [finsum_eq_sum_of_support_subset _ (col_support 0)]
    exact first_col (by simp)
  have hc : ∀ c, 1 ≤ c → ∑ᶠ r, a r c = 0 := fun c h => by
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' h
    rw [finsum_eq_sum_of_support_subset _ (col_support (c + 1))]
    exact other_col (by simp) (by simp)
  refine ⟨⟨fun r => (finite_toSet _).subset (row_support r),
    fun c => (finite_toSet _).subset (col_support c)⟩, ⟨hr, h0, hc⟩, ⟨by simp [hr], ?_⟩, ?_⟩
  · rw [finsum_eq_single _ 0 fun c h => hc c (Nat.one_le_iff_ne_zero.2 h), h0]
  · intro n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [Nat.add_sub_cancel]
    have rows : ∀ r < n, ∑ c ∈ range (n + 1), a r c = 0 := fun r h =>
      row_sum (by simp; omega) (by simp; omega)
    have total : ∑ r ∈ range (n + 1), ∑ c ∈ range (n + 1), a r c = 1 := by
      rw [sum_range_succ, last_row, sum_eq_zero fun r h => rows r (mem_range.1 h), zero_add]
    refine ⟨rows, last_row, first_col (by simp), fun c h1 h2 => ?_, total, ?_⟩
    · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' h1
      exact other_col (by simp; omega) (by simpa using h2)
    · rw [sum_comm]; exact total

end Arche.Developments.TwoWays.Claim4
