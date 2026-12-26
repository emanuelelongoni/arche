import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Tactic

open Ordinal
open scoped Ordinal

namespace Arche.Lessons.Next.N8Ordinals.Commuting

/-- Step 1. Multiples of one ordinal commute: both sums are `g * (m + n)`. -/
lemma multiples (g : Ordinal) (m n : ℕ) :
    g * m + g * n = g * (m + n : ℕ) ∧ g * n + g * m = g * (m + n : ℕ) := by
  constructor
  · rw [← mul_add, ← Nat.cast_add]
  · rw [← mul_add, ← Nat.cast_add, Nat.add_comm]

/-- The induction step of Step 2, for `a ≤ b`: the shorter one is taken away from the front. -/
lemma shorten {a b : Ordinal} (ha : 0 < a) (hab : a ≤ b) (h : a + b = b + a)
    (ih : ∀ x y : Ordinal, 0 < x → 0 < y → max x y < b → x + y = y + x →
      ∃ (g : Ordinal) (m n : ℕ), 1 ≤ m ∧ 1 ≤ n ∧ x = g * m ∧ y = g * n) :
    ∃ (g : Ordinal) (m n : ℕ), 1 ≤ m ∧ 1 ≤ n ∧ a = g * m ∧ b = g * n := by
  obtain ⟨r, rfl⟩ := exists_add_of_le hab
  rcases eq_or_ne r 0 with rfl | hr
  · exact ⟨a, 1, 1, le_rfl, le_rfl, by simp, by simp⟩
  have rpos : 0 < r := pos_of_ne_zero hr
  -- cancel `a` on the left
  have comm : a + r = r + a := by
    rw [add_assoc a r a] at h
    exact add_left_cancel h
  have rle : r ≤ a + r := le_add_self
  have rne : r ≠ a + r := by
    intro e
    have bigger : a + r < a + r + a := lt_add_of_pos_right _ ha
    have same : a + r = a + r + a := by
      calc a + r = a + (a + r) := congrArg (a + ·) e
        _ = a + r + a := h
    exact bigger.ne same
  have rlt : r < a + r := lt_of_le_of_ne rle rne
  have alt : a < a + r := lt_add_of_pos_right _ rpos
  obtain ⟨g, m, n, hm, hn, e, f⟩ := ih a r ha rpos (max_lt alt rlt) comm
  refine ⟨g, m, m + n, hm, by omega, e, ?_⟩
  rw [← (multiples g m n).1, ← e, ← f]

/-- Step 2, by induction on the larger one of the two ordinals. -/
lemma common : ∀ c a b : Ordinal, max a b = c → 0 < a → 0 < b → a + b = b + a →
    ∃ (g : Ordinal) (m n : ℕ), 1 ≤ m ∧ 1 ≤ n ∧ a = g * m ∧ b = g * n := by
  intro c
  induction c using WellFoundedLT.induction with
  | ind c ih =>
    intro a b hc ha hb h
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab] at hc
      subst hc
      exact shorten ha hab h fun x y hx hy hl hxy => ih _ hl x y rfl hx hy hxy
    · rw [max_eq_left hba] at hc
      subst hc
      obtain ⟨g, m, n, hm, hn, e, f⟩ :=
        shorten hb hba h.symm fun x y hx hy hl hxy => ih _ hl x y rfl hx hy hxy
      exact ⟨g, n, m, hn, hm, f, e⟩

/-- `ω + 1 + ω = ω * 2`. -/
lemma lost : (ω + 1 + ω : Ordinal) = ω * 2 := by
  rw [add_assoc, one_add_omega0, ← one_add_one_eq_two, mul_add, mul_one]

/-- `ω * 2 + 1 = (ω + 1) * 2`. -/
lemma double : (ω * 2 + 1 : Ordinal) = (ω + 1) * 2 := by
  rw [← one_add_one_eq_two, mul_add, mul_one, mul_add, mul_one, ← add_assoc, add_assoc ω 1 ω,
    one_add_omega0]

/-- **logic.ordinals.commuting.proof.** Two positive ordinals commute exactly if they are multiples
of one ordinal; with the two examples of the statement. -/
theorem commuting :
    (∀ a b : Ordinal, 0 < a → 0 < b →
      (a + b = b + a ↔
        ∃ (g : Ordinal) (m n : ℕ), 1 ≤ m ∧ 1 ≤ n ∧ a = g * m ∧ b = g * n)) ∧
    ((ω * 2 + 1 : Ordinal) = (ω + 1) * 2 ∧
      (ω + 1) + (ω * 2 + 1) = (ω * 2 + 1) + (ω + 1 : Ordinal)) ∧
    ((ω + 1 + ω : Ordinal) = ω * 2 ∧ (ω + (ω + 1) : Ordinal) ≠ (ω + 1) + ω) := by
  refine ⟨fun a b ha hb => ⟨common _ a b rfl ha hb, ?_⟩, ⟨double, ?_⟩, lost, ?_⟩
  · rintro ⟨g, m, n, -, -, rfl, rfl⟩
    rw [(multiples g m n).1, (multiples g m n).2]
  · rw [double]
    have := multiples (ω + 1 : Ordinal) 1 2
    simpa using this.1.trans this.2.symm
  · rw [lost, ← one_add_one_eq_two, mul_add, mul_one, ← add_assoc]
    exact (lt_add_of_pos_right _ one_pos).ne'

end Arche.Lessons.Next.N8Ordinals.Commuting
