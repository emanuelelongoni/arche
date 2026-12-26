import Mathlib.SetTheory.Ordinal.Exponential
import Mathlib.Tactic

open Ordinal
open scoped Ordinal

namespace Arche.Lessons.Next.N8Ordinals.Swallow

universe u

/-- Step 1, forwards: what is swallowed once is swallowed `n` times. -/
lemma again {a b : Ordinal} (h : a + b = b) (n : ℕ) : a * n + b = b := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, mul_add_one, add_assoc, h, ih]

/-- `a * ω` is the least upper bound of the `a * n`. -/
lemma least_bound (a : Ordinal) : IsLUB (Set.range fun n : ℕ => a * n) (a * ω) := by
  constructor
  · rintro _ ⟨n, rfl⟩
    exact mul_le_mul_right (natCast_lt_omega0 n).le a
  · intro c hc
    rw [mul_le_iff_of_isSuccLimit isSuccLimit_omega0]
    intro b hb
    obtain ⟨n, rfl⟩ := lt_omega0.mp hb
    exact hc ⟨n, rfl⟩

/-- Step 1. Part (a). -/
lemma swallow_iff (a b : Ordinal) : a + b = b ↔ a * ω ≤ b := by
  constructor
  · intro h
    refine (least_bound a).2 ?_
    rintro _ ⟨n, rfl⟩
    calc a * n ≤ a * n + b := le_self_add
      _ = b := again h n
  · intro h
    obtain ⟨r, rfl⟩ := exists_add_of_le h
    have front : a + a * ω = a * ω := by
      calc a + a * ω = a * (1 + ω) := by rw [mul_add, mul_one]
        _ = a * ω := by rw [one_add_omega0]
    rw [← add_assoc, front]

/-- Step 2. `(ω + 1) * n = ω * n + 1` for `n ≥ 1`. -/
lemma multiple (n : ℕ) : (ω + 1 : Ordinal.{u}) * (n + 1 : ℕ) = ω * (n + 1 : ℕ) + 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ (n + 1), mul_add_one, ih, mul_add_one, add_assoc, ← add_assoc 1 ω 1,
      one_add_omega0, ← add_assoc]

/-- Step 2. `ω * n ≤ (ω + 1) * n ≤ ω * (n + 1)`. -/
lemma between (n : ℕ) :
    (ω * n : Ordinal.{u}) ≤ (ω + 1) * n ∧ (ω + 1 : Ordinal.{u}) * n ≤ ω * (n + 1 : ℕ) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [multiple.{u}]
    refine ⟨le_self_add, ?_⟩
    rw [Nat.cast_succ (n + 1), mul_add_one]
    exact add_le_add_right one_lt_omega0.le _

/-- Step 2. The two least upper bounds agree. -/
lemma square : (ω + 1 : Ordinal.{u}) * ω = ω ^ 2 := by
  have sq : (ω ^ 2 : Ordinal.{u}) = ω * ω := pow_two _
  rw [sq]
  apply le_antisymm
  · refine (least_bound _).2 ?_
    rintro _ ⟨n, rfl⟩
    exact (between n).2.trans ((least_bound ω).1 ⟨n + 1, rfl⟩)
  · refine (least_bound _).2 ?_
    rintro _ ⟨n, rfl⟩
    exact (between n).1.trans ((least_bound (ω + 1)).1 ⟨n, rfl⟩)

/-- Step 3. Part (c). -/
lemma indecomposable (b : Ordinal) :
    (∀ a < b, a + b = b) ↔ ¬ ∃ a c : Ordinal, a < b ∧ c < b ∧ a + c = b := by
  constructor
  · rintro h ⟨a, c, ha, hc, e⟩
    have : a + c < a + b := (add_lt_add_iff_left a).mpr hc
    rw [h a ha] at this
    exact this.ne e
  · intro h a ha
    obtain ⟨r, hr⟩ := exists_add_of_le ha.le
    have rle : r ≤ b := hr ▸ le_add_self
    have req : r = b := by
      by_contra ne
      exact h ⟨a, r, ha, lt_of_le_of_ne rle ne, hr.symm⟩
    rw [req] at hr
    exact hr.symm

/-- **x.logic.ordinals.swallow.solution.** Parts (a), (b) and (c). -/
theorem swallow :
    (∀ a b : Ordinal.{u}, 0 < a → (a + b = b ↔ a * ω ≤ b)) ∧
    IsLeast {b : Ordinal.{u} | (ω + 1) + b = b} (ω ^ 2) ∧
    (∀ b : Ordinal.{u}, 0 < b →
      ((∀ a < b, a + b = b) ↔ ¬ ∃ a c : Ordinal, a < b ∧ c < b ∧ a + c = b)) := by
  refine ⟨fun a b _ => swallow_iff a b, ⟨?_, ?_⟩, fun b _ => indecomposable b⟩
  · exact (swallow_iff _ _).mpr square.le
  · intro b hb
    exact square.symm.le.trans ((swallow_iff _ _).mp hb)

end Arche.Lessons.Next.N8Ordinals.Swallow
