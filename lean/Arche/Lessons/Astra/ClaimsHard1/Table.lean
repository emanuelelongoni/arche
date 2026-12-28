import Mathlib

/-! The descending tick table in "All in one row". -/

namespace Arche.Lessons.Astra.ClaimsHard1.Table

open List

/-- Only cells 0 through T are used. The second component counts cell visits. -/
abbrev Sheet := (ℕ → Bool) × ℕ

def visit (a t : ℕ) (s : Sheet) : Sheet :=
  (Function.update s.1 t (s.1 t || (decide (a ≤ t) && s.1 (t - a))), s.2 + 1)

/-- Visit cells k - 1 through 0 in this order. -/
def sweep (a : ℕ) : ℕ → Sheet → Sheet
  | 0, s => s
  | k + 1, s => sweep a k (visit a k s)

def run (T : ℕ) : List ℕ → Sheet → Sheet
  | [], s => s
  | a :: xs, s => run T xs (sweep a (T + 1) s)

def start : Sheet := (fun t => decide (t = 0), 0)

lemma visits (T : ℕ) (xs : List ℕ) (s : Sheet) :
    (run T xs s).2 = s.2 + xs.length * (T + 1) := by
  have count (a k : ℕ) (r : Sheet) : (sweep a k r).2 = r.2 + k := by
    induction k generalizing r with
    | zero => simp [sweep]
    | succ k ih => rw [sweep, ih]; simp only [visit]; omega
  induction xs generalizing s with
  | nil => simp [run]
  | cons a xs ih =>
    rw [run, ih, count, length_cons, Nat.add_mul, one_mul]
    omega

/-- At cell t the smaller predecessor has not yet been visited in this sweep. -/
lemma tick (a k t : ℕ) (s : Sheet) :
    (sweep a k s).1 t = true ↔
      s.1 t = true ∨ t < k ∧ a ≤ t ∧ s.1 (t - a) = true := by
  induction k generalizing s with
  | zero => simp [sweep]
  | succ k ih =>
    rw [sweep, ih]
    rcases lt_trichotomy t k with h|h|h
    · have hp : t - a ≠ k := by omega
      simp [visit, Function.update_of_ne h.ne, Function.update_of_ne hp, h, h.trans (Nat.lt_succ_self k)]
    · subst t
      simp [visit]
    · simp [visit, Function.update_of_ne h.ne', not_lt.mpr h.le, not_le.mpr h]

lemma reachable (T : ℕ) (xs : List ℕ) (s : Sheet) (t : ℕ) (ht : t ≤ T) :
    (run T xs s).1 t = true ↔
      ∃ ys, ys <+ xs ∧ ys.sum ≤ t ∧ s.1 (t - ys.sum) = true := by
  induction xs generalizing s with
  | nil => simp [run]
  | cons a xs ih =>
    rw [run, ih]
    constructor
    · rintro ⟨ys, hy, hyt, h⟩
      rcases (tick _ _ _ _).mp h with h|⟨_, ha, h⟩
      · exact ⟨ys, hy.cons a, hyt, h⟩
      · refine ⟨a :: ys, hy.cons_cons a, ?_, ?_⟩
        · rw [sum_cons]; omega
        · rw [sum_cons, show t - (a + ys.sum) = t - ys.sum - a by omega]
          exact h
    · rintro ⟨ys, hy, hyt, h⟩
      cases hy with
      | cons _ hy => exact ⟨_, hy, hyt, (tick _ _ _ _).mpr (Or.inl h)⟩
      | @cons_cons ys _ _ hy =>
        rw [sum_cons] at hyt h
        refine ⟨ys, hy, by omega, (tick _ _ _ _).mpr (Or.inr ⟨by omega, by omega, ?_⟩)⟩
        rw [show t - ys.sum - a = t - (a + ys.sum) by omega]
        exact h

/-- Each input occurrence can be used at most once, even with repetitions.
The nonnegative case includes all positive amounts in the question. -/
theorem subset_table (T : ℕ) (xs : List ℕ) :
    (∀ t ≤ T, (run T xs start).1 t = true ↔ ∃ ys, ys <+ xs ∧ ys.sum = t) ∧
    (run T xs start).2 = xs.length * (T + 1) := by
  refine ⟨fun t ht => ?_, by simp [visits, start]⟩
  rw [reachable _ _ _ _ ht]
  simp only [start, decide_eq_true_eq, Nat.sub_eq_zero_iff_le, ← le_antisymm_iff]

end Arche.Lessons.Astra.ClaimsHard1.Table
