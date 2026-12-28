import Arche.Lessons.Next.C4Numeric.GaussSeidel

/-!
`lin.numeric.false-jacobi`: for a positive definite matrix Jacobi's method need not converge.
-/

set_option autoImplicit false

open Matrix Finset Filter Topology
noncomputable section
namespace Arche.Lessons.Next.C4Numeric.FalseJacobi

open Arche.Lessons.Next.C4Numeric.Rounds Arche.Lessons.Next.C4Numeric.GaussSeidel

/-- The matrix with `1` on the diagonal and `4/5` elsewhere. -/
def J : Matrix (Fin 3) (Fin 3) ℝ := !![1, 4/5, 4/5; 4/5, 1, 4/5; 4/5, 4/5, 1]

lemma J_symm : J.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J]

lemma J_form (x : Fin 3 → ℝ) : x ⬝ᵥ J *ᵥ x
    = 1/5 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) + 4/5 * (x 0 + x 1 + x 2) ^ 2 := by
  simp [J, dotProduct, mulVec, Fin.sum_univ_three]
  ring

lemma J_pos (x : Fin 3 → ℝ) (hx : x ≠ 0) : 0 < x ⬝ᵥ J *ᵥ x := by
  rw [J_form]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have : 0 < x i ^ 2 := by
    have : x i ≠ 0 := hi
    positivity
  fin_cases i <;> simp at this <;>
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 0 + x 1 + x 2)]

lemma J_jacobi (s : ℝ) (x' : Fin 3 → ℝ) (h : IsJacobi J 0 (fun _ => s) x') :
    x' = fun _ => -(8/5) * s := by
  have e0 : univ.erase (0 : Fin 3) = {1, 2} := by decide
  have e1 : univ.erase (1 : Fin 3) = {0, 2} := by decide
  have e2 : univ.erase (2 : Fin 3) = {0, 1} := by decide
  ext i
  rw [h i]
  fin_cases i <;> simp [J, e0, e1, e2] <;> ring

/-- lin.numeric.false-jacobi.witness: the matrix `J` is symmetric and positive definite; from
`(1,1,1)` Jacobi's method for `J x = 0` gives `(-8/5)^k (1,1,1)`, which does not converge. The method
of Gauss and Seidel converges for `J`. The last part is the negation of the claim. -/
theorem falseJacobi :
    J.IsSymm ∧
    (∀ x : Fin 3 → ℝ, x ⬝ᵥ J *ᵥ x
      = 1/5 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) + 4/5 * (x 0 + x 1 + x 2) ^ 2) ∧
    (∀ x : Fin 3 → ℝ, x ≠ 0 → 0 < x ⬝ᵥ J *ᵥ x) ∧
    (∀ s : ℝ, IsJacobi J 0 (fun _ => s) (fun _ => -(8/5) * s)) ∧
    (∀ x : ℕ → Fin 3 → ℝ, (∀ k, IsJacobi J 0 (x k) (x (k + 1))) → x 0 = (fun _ => 1) →
      (∀ k, x k = fun _ => (-(8/5)) ^ k) ∧
      (∀ k, ‖WithLp.toLp 2 (x (k + 1))‖ = 1.6 * ‖WithLp.toLp 2 (x k)‖) ∧
      ¬ ∃ L, Tendsto x atTop (𝓝 L)) ∧
    (∀ (b : Fin 3 → ℝ) (x : ℕ → Fin 3 → ℝ), (∀ k, IsSeidel J b (x k) (x (k + 1))) →
      Tendsto x atTop (𝓝 (J⁻¹ *ᵥ b))) ∧
    ¬ ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), A.IsSymm → (∀ x, x ≠ 0 → 0 < x ⬝ᵥ A *ᵥ x) →
      ∀ (b : Fin n → ℝ) (x : ℕ → Fin n → ℝ), (∀ k, IsJacobi A b (x k) (x (k + 1))) →
        ∃ L, Tendsto x atTop (𝓝 L) := by
  have hJ i := (diag_pos J_pos i).ne'
  have next (s : ℝ) : IsJacobi J 0 (fun _ => s) (fun _ => -(8/5) * s) := by
    have r := (isJacobi_iff hJ 0 (fun _ => s) _).mpr rfl
    rwa [J_jacobi s _ r] at r
  have seq (x : ℕ → Fin 3 → ℝ) (hx : ∀ k, IsJacobi J 0 (x k) (x (k + 1)))
      (h0 : x 0 = fun _ => 1) (k : ℕ) : x k = fun _ => (-(8/5)) ^ k := by
    induction k with
    | zero => simp [h0]
    | succ k ih =>
      have := hx k
      rw [ih] at this
      rw [J_jacobi _ _ this, pow_succ']
  have div (x : ℕ → Fin 3 → ℝ) (hx : ∀ k, IsJacobi J 0 (x k) (x (k + 1)))
      (h0 : x 0 = fun _ => 1) : ¬ ∃ L, Tendsto x atTop (𝓝 L) := by
    rintro ⟨L, hL⟩
    have b := (((tendsto_pi_nhds.mp hL) 0).norm).bddAbove_range
    obtain ⟨B, hB⟩ := b
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt B (show (1 : ℝ) < 8/5 by norm_num)
    have : ‖x k 0‖ ≤ B := hB ⟨k, rfl⟩
    rw [seq x hx h0 k] at this
    simp only [norm_pow, norm_neg] at this
    norm_num at this hk
    linarith
  refine ⟨J_symm, J_form, J_pos, next, fun x hx h0 => ⟨seq x hx h0, fun k => ?_, div x hx h0⟩,
    fun b x hx => ?_, fun claim => ?_⟩
  · have e : x (k + 1) = (-(8/5) : ℝ) • x k := by
      rw [seq x hx h0, seq x hx h0]
      ext i
      simp [pow_succ']
    rw [e, WithLp.toLp_smul, norm_smul]
    norm_num
  · obtain ⟨_, _, p, hp, _, lim⟩ := gaussSeidel (by norm_num) J_symm J_pos b
    have hd := (isUnit_iff_isUnit_det J).mp (isUnit_of_pos J_pos)
    have : J⁻¹ *ᵥ b = p := by rw [← hp, mulVec_mulVec, nonsing_inv_mul _ hd, one_mulVec]
    rw [this]
    exact lim x hx
  · let x : ℕ → Fin 3 → ℝ := fun k _ => (-(8/5)) ^ k
    have hx : ∀ k, IsJacobi J 0 (x k) (x (k + 1)) := fun k => by
      simpa [x, pow_succ'] using next ((-(8/5)) ^ k)
    exact div x hx (by simp [x]) (claim 3 J J_symm J_pos 0 x hx)

end Arche.Lessons.Next.C4Numeric.FalseJacobi
