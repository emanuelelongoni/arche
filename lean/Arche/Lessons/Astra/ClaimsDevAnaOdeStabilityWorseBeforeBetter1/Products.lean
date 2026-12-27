import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevAnaOdeStabilityWorseBeforeBetter1.Products

open Matrix
def A : Matrix (Fin 2) (Fin 2) ℝ := !![0,2;0,0]
def B : Matrix (Fin 2) (Fin 2) ℝ := !![0,0;2,0]
def q (x : Fin 2 → ℝ) := x 0 ^ 2 + 16 * x 1 ^ 2

theorem certificate :
    A^2 = 0 ∧ B^2 = 0 ∧ (∀ k : ℕ, ((A*B)^k) 0 0 = 4^k) ∧
    (∀ x, q (A *ᵥ x) ≤ q x / 4) ∧
    ∀ {n ι E : Type} [Fintype n] [DecidableEq n] [NormedAddCommGroup E] [NormedSpace ℝ E]
      (e : (n → ℝ) ≃L[ℝ] E) (M : ι → Matrix n n ℝ) (r : ℝ), r < 1 →
      (∀ i x, ‖e (M i *ᵥ x)‖ ≤ r * ‖e x‖) →
      ∀ w : ℕ → List ι, (∀ k, (w k).length = k) →
        Tendsto (fun k => ((w k).map M).prod) atTop (𝓝 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A, pow_two, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [B, pow_two, Matrix.mul_apply, Fin.sum_univ_two]
  · intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, ih, pow_succ]
      norm_num [A,B, Matrix.mul_apply, Fin.sum_univ_two]
  · intro x
    simp [q, A, mulVec, dotProduct, Fin.sum_univ_two]
    nlinarith [sq_nonneg (x 0)]
  · intro n ι E _ _ _ _ e M r hr h w hw
    let s := max r 0
    have hs : 0 ≤ s := le_max_right _ _
    have bound (x : n → ℝ) (l : List ι) :
        ‖e ((l.map M).prod *ᵥ x)‖ ≤ s ^ l.length * ‖e x‖ := by
      induction l with
      | nil => simp
      | cons i l ih =>
        rw [List.map_cons, List.prod_cons, ← mulVec_mulVec, List.length_cons, pow_succ', mul_assoc]
        exact (h i _).trans (mul_le_mul (le_max_left _ _) ih (norm_nonneg _) hs)
    have lim (x : n → ℝ) : Tendsto (fun k => ((w k).map M).prod *ᵥ x) atTop (𝓝 0) := by
      have z : Tendsto (fun k => e (((w k).map M).prod *ᵥ x)) atTop (𝓝 0) := by
        apply squeeze_zero_norm (fun k => (bound x (w k)).trans_eq (by rw [hw]))
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hs
          (max_lt hr zero_lt_one)).mul_const ‖e x‖
      simpa [Function.comp_def] using (e.symm.continuous.tendsto _).comp z
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    simpa using tendsto_pi_nhds.mp (lim (Pi.single j 1)) i

end Arche.Lessons.Astra.ClaimsDevAnaOdeStabilityWorseBeforeBetter1.Products
