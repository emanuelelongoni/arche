import Mathlib

/-!
# Small entries and the powers of a matrix

If the entries of a complex `n` by `n` matrix are at most `c` in absolute value and `n * c < 1`,
then its powers tend to `0`. Entries that are merely small do not suffice, and they are not needed.
-/

open Filter Topology

namespace Arche.Lessons.Next.OdeStability.SmallEntries

/-- No entry of `A x` is larger in absolute value than `n * c` times a bound for those of `x`. -/
lemma norm_mulVec_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {c : ℝ}
    (hA : ∀ i j, ‖A i j‖ ≤ c) {x : Fin n → ℂ} {m : ℝ} (hx : ∀ j, ‖x j‖ ≤ m) (i : Fin n) :
    ‖(A.mulVec x) i‖ ≤ n * c * m := by
  have hc : 0 ≤ c := (norm_nonneg _).trans (hA i i)
  calc ‖∑ j, A i j * x j‖ ≤ ∑ j, ‖A i j * x j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin n, c * m := Finset.sum_le_sum fun j _ => by
        rw [norm_mul]
        exact mul_le_mul (hA i j) (hx j) (norm_nonneg _) hc
    _ = n * c * m := by simp [mul_assoc]

/-- The entries of `A ^ k` are at most `(n * c) ^ k` in absolute value. -/
lemma norm_pow_apply_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {c : ℝ}
    (hA : ∀ i j, ‖A i j‖ ≤ c) (k : ℕ) (i j : Fin n) : ‖(A ^ k) i j‖ ≤ (n * c) ^ k := by
  induction k generalizing i with
  | zero =>
    rw [pow_zero, pow_zero, Matrix.one_apply]
    split_ifs <;> simp
  | succ k ih =>
    rw [pow_succ', pow_succ']
    exact norm_mulVec_le hA (x := fun l => (A ^ k) l j) ih i

/-- The matrix with all entries `1 / n` fixes the vector `(1, ..., 1)`. -/
lemma mulVec_ones {n : ℕ} (hn : 0 < n) :
    (Matrix.of fun _ _ : Fin n => (1 / n : ℂ)).mulVec (fun _ => 1) = fun _ => 1 := by
  have h : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  funext i
  simp [Matrix.mulVec, dotProduct, h]

/-- If a matrix fixes `(1, ..., 1)` and `n ≥ 1`, the entries of its powers do not all tend to `0`. -/
lemma not_tendsto_of_fixes_ones {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.mulVec (fun _ => 1) = fun _ => 1) :
    ¬ ∀ i j, Tendsto (fun k : ℕ => (A ^ k) i j) atTop (𝓝 0) := by
  intro h
  have hk : ∀ k : ℕ, (A ^ k).mulVec (fun _ => 1) = fun _ => 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, hA, ih]
  let i : Fin n := ⟨0, hn⟩
  have hs : Tendsto (fun k : ℕ => ∑ j, (A ^ k) i j) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun j _ => h i j
  have h1 : (fun k : ℕ => ∑ j, (A ^ k) i j) = fun _ => 1 := by
    funext k
    simpa [Matrix.mulVec, dotProduct] using congrFun (hk k) i
  rw [h1] at hs
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hs)

/-- Certificate for the claim `m10` ("Steps": small entries) of the reading
`dev.ana.ode.stability.worse-before-better`: entries of absolute value at most `c` with `n * c < 1`
make the powers tend to `0`; the matrix with all entries `1 / n` fixes `(1, ..., 1)` and its powers
do not tend to `0`; and the matrix with rows `(0, 1000)`, `(0, 0)` has square `0`. -/
theorem certificate :
    (∀ (n : ℕ), 0 < n → ∀ (A : Matrix (Fin n) (Fin n) ℂ) (c : ℝ),
      (∀ i j, ‖A i j‖ ≤ c) → n * c < 1 →
      ∀ i j, Tendsto (fun k : ℕ => (A ^ k) i j) atTop (𝓝 0)) ∧
    (∀ (n : ℕ), 0 < n →
      (Matrix.of fun _ _ : Fin n => (1 / n : ℂ)).mulVec (fun _ => 1) = (fun _ => 1) ∧
      ¬ ∀ i j, Tendsto
        (fun k : ℕ => ((Matrix.of fun _ _ : Fin n => (1 / n : ℂ)) ^ k) i j) atTop (𝓝 0)) ∧
    (!![0, 1000; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) ^ 2 = 0 := by
  refine ⟨fun n _ A c hA hc i j => ?_, fun n hn => ⟨mulVec_ones hn, ?_⟩, ?_⟩
  · have h0 : 0 ≤ (n : ℝ) * c :=
      mul_nonneg n.cast_nonneg ((norm_nonneg _).trans (hA i j))
    exact squeeze_zero_norm (fun k => norm_pow_apply_le hA k i j)
      (tendsto_pow_atTop_nhds_zero_of_lt_one h0 hc)
  · exact not_tendsto_of_fixes_ones hn (mulVec_ones hn)
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two]

end Arche.Lessons.Next.OdeStability.SmallEntries
