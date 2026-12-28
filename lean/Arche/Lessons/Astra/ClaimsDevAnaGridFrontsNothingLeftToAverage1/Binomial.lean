import Mathlib

open MeasureTheory ProbabilityTheory

namespace Arche.Lessons.Astra.ClaimsDevAnaGridFrontsNothingLeftToAverage1.Binomial

variable (p : unitInterval)

private noncomputable def tail (n : ℕ) (j : ℤ) :=
  (binomial n p).real {k : ℕ | j ≤ (k : ℤ)}

private lemma full (n : ℕ) (j : ℤ) (hj : j ≤ 0) : tail p n j = 1 := by
  have h : {k : ℕ | j ≤ (k : ℤ)} = Set.univ := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    omega
  rw [tail, h, probReal_univ]

private lemma diff (n k : ℕ) :
    tail p n k = tail p n (k+1) + (binomial n p).real {k} := by
  have h : {i : ℕ | (k : ℤ) ≤ i} = {i : ℕ | (k : ℤ)+1 ≤ i} ∪ {k} := by
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]
    omega
  unfold tail
  rw [h, measureReal_union _ (measurableSet_singleton k)]
  simp

private lemma pascal (n k : ℕ) :
    (binomial (n+1) p).real {k+1} =
    (1-(p : ℝ)) * (binomial n p).real {k+1} + (p : ℝ) * (binomial n p).real {k} := by
  simp only [binomial_real_singleton, Nat.choose_succ_succ, Nat.cast_add, Nat.add_sub_add_right]
  by_cases h : k < n
  · rw [show n-k = n-(k+1)+1 by omega, pow_succ, pow_succ (1-(p : ℝ))]
    ring
  · rw [Nat.choose_eq_zero_of_lt (show n < k+1 by omega), Nat.cast_zero, pow_succ]
    ring

private lemma step (n : ℕ) (j : ℤ) :
    tail p (n+1) j = (1-(p : ℝ))*tail p n j + (p : ℝ)*tail p n (j-1) := by
  by_cases hj : j ≤ 0
  · rw [full p _ _ hj, full p _ _ hj, full p _ _ (by omega)]
    ring
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = (k : ℤ)+1 := ⟨(j-1).toNat, by omega⟩
  rw [add_sub_cancel_right]
  clear hj
  induction k with
  | zero =>
    have d := diff p (n+1) 0
    have e := diff p n 0
    simp only [Nat.cast_zero, zero_add, full p _ 0 le_rfl, binomial_real_zero] at d e ⊢
    rw [pow_succ] at d
    linear_combination (1-(p : ℝ)) * e - d
  | succ k ih =>
    have a := diff p (n+1) (k+1)
    have b := diff p n (k+1)
    have c := diff p n k
    rw [pascal] at a
    push_cast at a b ⊢
    linear_combination ih + (1-(p : ℝ)) * b + (p : ℝ) * c - a

/-- After n updates the front is exactly the upper tail of the binomial law. -/
theorem m3 (n : ℕ) (j : ℤ) :
    ((fun (v : ℤ → ℝ) (i : ℤ) => (1-(p : ℝ))*v i + (p : ℝ)*v (i-1))^[n]
      (fun i => if i ≤ 0 then 1 else 0)) j =
    (binomial n p).real {k : ℕ | j ≤ (k : ℤ)} := by
  induction n generalizing j with
  | zero =>
    by_cases hj : j ≤ 0 <;> simp [binomial_zero, Measure.real,
      Set.indicator, hj]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (congrArg₂ (fun x y : ℝ => (1-(p : ℝ))*x + (p : ℝ)*y)
      (ih j) (ih (j-1))).trans (step p n j).symm

end Arche.Lessons.Astra.ClaimsDevAnaGridFrontsNothingLeftToAverage1.Binomial
