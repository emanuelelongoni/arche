import Mathlib

namespace Arche.Lessons.Counting.Zeckendorf
open Nat

def valid : List ℕ → Prop
  | [] => True
  | k :: l => 2 ≤ k ∧ (∀ j ∈ l, j+2 ≤ k) ∧ valid l

def value (l : List ℕ) := (l.map fib).sum

@[simp] lemma consValue (k : ℕ) (l : List ℕ) :
    value (k :: l) = fib k + value l := by simp [value]

lemma bounds (k : ℕ) (l : List ℕ) (h : valid (k :: l)) :
    fib k ≤ value (k :: l) ∧ value (k :: l) < fib (k+1) := by
  induction l generalizing k with
  | nil =>
    simpa [value] using fib_lt_fib_succ h.1
  | cons j l ih =>
    have gap := h.2.1 j (by simp)
    have tail := (ih j h.2.2).2.trans_le (fib_mono (show j+1 ≤ k-1 by omega))
    rw [consValue, fib_add_one (show k ≠ 0 by omega)]
    omega

lemma leading (n : ℕ) (hn : 0 < n) :
    ∃ k, 2 ≤ k ∧ fib k ≤ n ∧ n < fib (k+1) := by
  have ex : ∃ i, n < fib i := ⟨n+2, by have := le_fib_add_one (n+2); omega⟩
  let i := Nat.find ex
  have hi : n < fib i := Nat.find_spec ex
  have big : 2 < i := by
    by_contra! h
    have := fib_mono h
    rw [fib_two] at this
    omega
  refine ⟨i-1, by omega, Nat.le_of_not_gt (Nat.find_min ex (show i-1 < i by omega)), ?_⟩
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ i)]

lemma greedy (n : ℕ) : ∃ l, valid l ∧ value l = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hz : n = 0
    · exact ⟨[], trivial, hz.symm⟩
    obtain ⟨k, hk, lo, hi⟩ := leading n (by omega)
    have pos := fib_mono hk
    rw [fib_two] at pos
    rw [fib_add_one (by omega : k ≠ 0)] at hi
    obtain ⟨l, hl, eq⟩ := ih (n-fib k) (by omega)
    refine ⟨k :: l, ⟨hk, ?_, hl⟩, by rw [consValue, eq]; omega⟩
    intro j hj
    have small : fib j ≤ value l := List.single_le_sum (by intros; omega) _ (List.mem_map_of_mem hj)
    by_contra! bad
    have := fib_mono (show k-1 ≤ j by omega)
    omega

lemma unique (l r : List ℕ) (hl : valid l) (hr : valid r)
    (e : value l = value r) : l = r := by
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => rfl
    | cons j r =>
      have := (fib_mono hr.1).trans (bounds j r hr).1
      rw [← e, fib_two] at this
      exact False.elim (by simp [value] at this)
  | cons k l ih =>
    obtain ⟨a,b⟩ := bounds k l hl
    cases r with
    | nil =>
      have := (fib_mono hl.1).trans a
      rw [e, fib_two] at this
      simp [value] at this
    | cons j r =>
      obtain ⟨c,d⟩ := bounds j r hr
      have same : k = j := by
        rcases lt_trichotomy k j with h|h|h
        · have := fib_mono (show k+1 ≤ j from h); omega
        · exact h
        · have := fib_mono (show j+1 ≤ k from h); omega
      subst j
      simp only [consValue, add_right_inj] at e
      exact congrArg (List.cons k) (ih r hl.2.2 hr.2.2 e)

/-- comb.count.zeckendorf.proof. Descending lists with gap at least two. -/
theorem representation (n : ℕ) : ∃! l, valid l ∧ value l = n := by
  obtain ⟨l,h,e⟩ := greedy n
  exact ⟨l, ⟨h,e⟩, fun r hr => unique r l hr.1 h (hr.2.trans e.symm)⟩
end Arche.Lessons.Counting.Zeckendorf
