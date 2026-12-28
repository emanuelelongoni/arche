import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaGridReachNewsTooLate1.Steps

noncomputable section

def start (j : ℤ) : ℝ := if j = 0 then 1 else if j = 1 then 2 else if j = 2 then 1 else 0

def step (v : ℤ → ℝ) (j : ℤ) := v j - 2 * (v j - v (j-1))

def first (j : ℤ) : ℝ := if j = 0 then -1 else if j = 2 then 3 else if j = 3 then 2 else 0

def second (j : ℤ) : ℝ := if j = 0 then 1 else if j = 1 then -2 else if j = 2 then -3
  else if j = 3 then 4 else if j = 4 then 4 else 0

lemma reach (n : ℕ) (j : ℤ) (v w : ℤ → ℝ)
    (agree : ∀ i : ℤ, j - n ≤ i → i ≤ j → v i = w i) :
    step^[n] v j = step^[n] w j := by
  induction n generalizing j with
  | zero => exact agree j (by simp) le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    rw [step, step]
    rw [ih j (fun i a b => agree i (by omega) b),
      ih (j-1) (fun i a b => agree i (by omega) (by omega))]

lemma zeros (n : ℕ) (j : ℤ) : step^[n] (fun _ => 0) j = 0 := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih => simp [Function.iterate_succ_apply', step, ih]

/-- Claim m1. On the finer grid the index i corresponds to i/10 metres. -/
theorem table :
    step start = first ∧ step^[2] start = second ∧
    (∀ v w, (∀ i : ℤ, 6 ≤ i → i ≤ 11 → v i = w i) → step^[5] v 11 = step^[5] w 11) ∧
    step^[5] start 11 = 0 ∧
    (∀ v w, (∀ i : ℤ, 6 ≤ (i : ℝ)/10 → (i : ℝ)/10 ≤ 11 → v i = w i) →
      step^[50] v 110 = step^[50] w 110) ∧
    (∀ v, (∀ i : ℤ, 6 ≤ (i : ℝ)/10 → (i : ℝ)/10 ≤ 11 → v i = 0) →
      step^[50] v 110 = 0) := by
  have one : step start = first := by
    funext j
    by_cases h : 0 ≤ j ∧ j ≤ 3
    · obtain ⟨hl,hu⟩ := h
      interval_cases j <;> norm_num [step, start, first]
    · unfold step first start
      split_ifs <;> first | omega | norm_num
  have fine (v w : ℤ → ℝ) (h : ∀ i : ℤ, 6 ≤ (i : ℝ)/10 → (i : ℝ)/10 ≤ 11 → v i = w i) :
      step^[50] v 110 = step^[50] w 110 := by
    apply reach
    intro i hi hj
    norm_num at hi
    have a : (60 : ℝ) ≤ i := by exact_mod_cast hi
    have b : (i : ℝ) ≤ 110 := by exact_mod_cast hj
    exact h i (by linarith) (by linarith)
  refine ⟨one, ?_, ?_, ?_, fine, ?_⟩
  · rw [Function.iterate_succ_apply', Function.iterate_one, one]
    funext j
    by_cases h : 0 ≤ j ∧ j ≤ 4
    · obtain ⟨hl,hu⟩ := h
      interval_cases j <;> norm_num [step, first, second]
    · unfold step first second
      split_ifs <;> first | omega | norm_num
  · exact fun v w h => reach 5 11 v w (by norm_num; exact h)
  · refine (reach 5 11 start (fun _ => 0) ?_).trans (zeros _ _)
    intro i hi _
    unfold start
    split_ifs <;> first | omega | rfl
  · exact fun v h => (fine v (fun _ => 0) h).trans (zeros _ _)

/-- Claim m2. The quadratic already distinguishes every other ratio. -/
theorem exactness (r h : ℝ) (hh : 0 < h) :
    (∀ (f : ℝ → ℝ) (x : ℝ), (1-r)*f x + r*f (x-h) = f (x-r*h)) ↔ r = 0 ∨ r = 1 := by
  constructor
  · intro test
    have e := test (fun x => x^2) 0
    have p : r * (r-1) * h^2 = 0 := by linear_combination -e
    simpa [sub_eq_zero] using (mul_eq_zero.mp p).resolve_right (pow_ne_zero _ hh.ne')
  · rintro (rfl | rfl) f x <;> ring_nf

end
end Arche.Lessons.Astra.ClaimsDevAnaGridReachNewsTooLate1.Steps
