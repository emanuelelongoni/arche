import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevProbEvidencePValueSevenInAThousand1.Recurrence
open MeasureTheory ProbabilityTheory
noncomputable section

abbrev law (n : ℕ) := Measure.pi (fun _ : Fin n => gaussianReal 0 1)

def partialSum {n : ℕ} (e : Fin n → ℝ) (j : Fin n) :=
  ∑ i, if i ≤ j then e i else 0

def safe (n k : ℕ) (x : ℝ) : Set (Fin n → ℝ) :=
  {e | ∀ j, |x + partialSum e j| < 1.96 * Real.sqrt (k + (j.val : ℝ) + 1)}

def survival : ℕ → ℕ → ℝ → ℝ
  | 0, _, _ => 1
  | n + 1, k, x => ∫ z, if |x + z| < 1.96 * Real.sqrt (k + (1:ℝ))
      then survival n (k+1) (x+z) else 0 ∂gaussianReal 0 1

lemma safe_measurable (n k : ℕ) (x : ℝ) : MeasurableSet (safe n k x) := by
  unfold safe
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro j
  apply measurableSet_lt _ measurable_const
  apply Measurable.abs
  apply measurable_const.add
  change Measurable (fun e : Fin n → ℝ => ∑ i, if i ≤ j then e i else 0)
  apply Finset.measurable_fun_sum
  intro i _
  by_cases hi : i ≤ j <;> simp [hi]; fun_prop

lemma safe_step {n : ℕ} (k : ℕ) (x z : ℝ) (e : Fin n → ℝ) :
    (Fin.cons z e : Fin (n+1) → ℝ) ∈ safe (n+1) k x ↔
    |x+z| < 1.96 * Real.sqrt (k + (1:ℝ)) ∧ e ∈ safe n (k+1) (x+z) := by
  simp only [safe, Set.mem_ofPred_eq, Fin.forall_fin_succ]
  have h0 : partialSum (Fin.cons z e : Fin (n+1) → ℝ) 0 = z := by
    simp [partialSum]
  have h1 (j : Fin n) : partialSum (Fin.cons z e : Fin (n+1) → ℝ) j.succ =
      z + partialSum e j := by
    simp [partialSum, Fin.sum_univ_succ]
  simp only [h0, h1, Fin.val_zero, Fin.val_succ, Nat.cast_zero, Nat.cast_add,
    Nat.cast_one, add_zero, ← add_assoc]
  simp only [add_right_comm (k : ℝ) (1:ℝ)]

lemma reduce (n k : ℕ) (x : ℝ) :
    (law n).real (safe n k x) = survival n k x := by
  induction n generalizing k x with
  | zero =>
    have he : safe 0 k x = Set.univ := by ext e; simp [safe]
    rw [he, probReal_univ, survival]
  | succ n ih =>
    let F := (safe (n+1) k x).indicator (1 : (Fin (n+1) → ℝ) → ℝ)
    have hF : Integrable F (law (n+1)) :=
      (integrable_const (1:ℝ)).indicator (safe_measurable _ _ _)
    have mp := (measurePreserving_piFinSuccAbove
      (fun _ : Fin (n+1) => gaussianReal 0 1) 0).symm
    have hf := (mp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hF
    rw [← integral_indicator_one (safe_measurable _ _ _), ← mp.integral_comp',
      integral_prod (fun p => (safe (n+1) k x).indicator (1 : (Fin (n+1) → ℝ) → ℝ)
          ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm p)) hf, survival]
    apply integral_congr_ae
    filter_upwards with z
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_zero]
    change (∫ e, F (Fin.cons z e) ∂law n) = _
    by_cases hz : |x+z| < 1.96 * Real.sqrt (k + (1:ℝ))
    · rw [ite_eq_left hz, ← ih, ← integral_indicator_one (safe_measurable _ _ _)]
      apply integral_congr_ae
      filter_upwards with e
      have eq := safe_step k x z e
      simp only [hz, true_and] at eq
      by_cases he : e ∈ safe n (k+1) (x+z)
      · exact (Set.indicator_of_mem (eq.mpr he) _).trans (Set.indicator_of_mem he (1 : (Fin n → ℝ) → ℝ)).symm
      · exact (Set.indicator_of_notMem (mt eq.mp he) _).trans (Set.indicator_of_notMem he _).symm
    · simp [F, safe_step, hz]

theorem crossing (n : ℕ) :
    (law n).real {e | ∃ j : Fin n, 1.96 * Real.sqrt ((j.val : ℝ) + 1) ≤ |partialSum e j|} =
      1 - survival n 0 0 := by
  rw [← reduce, ← probReal_compl_eq_one_sub (safe_measurable _ _ _)]
  congr 1
  ext e
  simp [safe]

/-- Survival defined directly as the probability of the inequalities. -/
def q (n k : ℕ) (x : ℝ) := (law n).real (safe n k x)

/-- Full probability recursion. The integrand vanishes outside the
one-step safe event. No division by the mass of that event occurs. -/
theorem certificate :
    (∀ k x, q 0 k x = 1) ∧
    (∀ n k x, q (n+1) k x =
      ∫ z, (if |x+z| < 1.96 * Real.sqrt (k + (1:ℝ))
        then q n (k+1) (x+z) else 0) ∂gaussianReal 0 1) ∧
    ∀ n : ℕ, (law n).real {e | ∃ j : Fin n,
      1.96 * Real.sqrt ((j.val : ℝ) + 1) ≤ |partialSum e j|} = 1 - q n 0 0 := by
  refine ⟨fun k x => ?_, fun n k x => ?_, fun n => ?_⟩
  · rw [q, reduce, survival]
  · simp only [q, reduce, survival]
  · rw [q, reduce, crossing]

end
end Arche.Lessons.Astra.ClaimsDevProbEvidencePValueSevenInAThousand1.Recurrence
