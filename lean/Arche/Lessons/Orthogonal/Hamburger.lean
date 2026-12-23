import Mathlib
noncomputable section
open Polynomial MeasureTheory Filter Finset
namespace Arche.Lessons.Orthogonal.Hamburger

def form (m : ℕ → ℝ) (n : ℕ) (c : ℕ → ℝ) :=
  ∑ i ∈ range (n+1), ∑ j ∈ range (n+1), m (i+j) * c i * c j

def test (n : ℕ) (c : ℕ → ℝ) : ℝ[X] :=
  ∑ i ∈ range (n+1), C (c i) * X^i

lemma nz {n : ℕ} {c : ℕ → ℝ} (hc : ∃ i ≤ n, c i ≠ 0) : test n c ≠ 0 := by
  obtain ⟨i,hi,he⟩ := hc
  intro e
  apply he
  have t := congrArg (fun p : ℝ[X] => p.coeff i) e
  simpa [test, finsetSum_coeff, coeff_C_mul_X_pow, hi] using t

variable (μ : Measure ℝ) (hint : ∀ i : ℕ, Integrable (fun x : ℝ => x^i) μ)
include hint

lemma integralForm (n : ℕ) (c : ℕ → ℝ) :
    Integrable (fun x => (eval x (test n c))^2) μ ∧
    (∫ x, (eval x (test n c))^2 ∂μ) =
      form (fun i => ∫ x : ℝ, x^i ∂μ) n c := by
  have e (x : ℝ) : (eval x (test n c))^2 =
      ∑ i ∈ range (n+1), ∑ j ∈ range (n+1), x^(i+j) * c i * c j := by
    simp only [test, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, sq, sum_mul, mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [pow_add]; ring
  have t (i j : ℕ) := ((hint (i+j)).mul_const (c i)).mul_const (c j)
  simp_rw [e]
  constructor
  · exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => t i j
  · rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => t i j]
    apply sum_congr rfl
    intro i _
    rw [integral_finsetSum _ fun j _ => t i j]
    simp only [integral_mul_const]

/-- ana.orthogonal.hamburger.proof, step 1. Necessity and strictness on infinite support. -/
theorem necessity (n : ℕ) (c : ℕ → ℝ) :
    let Q := form (fun i => ∫ x : ℝ, x^i ∂μ) n c
    0 ≤ Q ∧ ((∀ s : Finset ℝ, 0 < μ (↑s : Set ℝ)ᶜ) → (∃ i ≤ n, c i ≠ 0) → 0 < Q) := by
  obtain ⟨hi,he⟩ := integralForm μ hint n c
  dsimp only
  rw [← he]
  refine ⟨integral_nonneg fun x => sq_nonneg _, ?_⟩
  intro ht hc
  apply (integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun x => sq_nonneg _) hi).2
  apply lt_of_lt_of_le (ht (test n c).roots.toFinset)
  apply measure_mono
  intro x
  simp [Function.mem_support, mem_roots (nz hc), IsRoot]

end Arche.Lessons.Orthogonal.Hamburger
