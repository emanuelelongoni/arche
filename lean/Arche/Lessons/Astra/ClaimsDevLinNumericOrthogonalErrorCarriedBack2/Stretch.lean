import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevLinNumericOrthogonalErrorCarriedBack2.Stretch
open Matrix Finset
open scoped Matrix.Norms.L2Operator
noncomputable section

abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)
variable {n : ℕ}
def act (A : M n) (x : V n) : V n := toEuclideanLin A x
def factors (A : M n) := {r : ℝ | ∃ x : V n, ‖x‖ = 1 ∧ ‖act A x‖ = r}
def condition (A : M n) (k : ℝ) :=
  ∃ l u : ℝ, 0 < l ∧ IsLeast (factors A) l ∧ IsGreatest (factors A) u ∧ u / l = k

lemma diagonal_apply (d : Fin n → ℝ) (x : V n) (i : Fin n) :
    act (diagonal d) x i = d i * x i := by
  change (∑ j, diagonal d i j * x j) = _
  simp [Matrix.diagonal_apply]

lemma witness (d : Fin n → ℝ) (i : Fin n) (h : 0 ≤ d i) :
    d i ∈ factors (diagonal d) := by
  let x : V n := WithLp.toLp 2 (Pi.single i (1:ℝ))
  have nx : ‖x‖ = 1 := by simp [EuclideanSpace.norm_eq,x,Pi.single_apply]
  have hx : act (diagonal d) x = d i • x := by
    ext j
    rw [diagonal_apply]
    by_cases hj : j = i <;> simp [x,Pi.single_apply,hj]
  exact ⟨x,nx,by rw [hx,norm_smul,nx,mul_one,Real.norm_of_nonneg h]⟩

lemma result (d : Fin n → ℝ) (i j : Fin n) (hp : 0 < d i)
    (h : ∀ k, d i ≤ d k ∧ d k ≤ d j) :
    condition (diagonal d) (d j / d i) := by
  have pos : 0 ≤ d j := hp.le.trans (h j).1
  refine ⟨d i,d j,hp,⟨witness d i hp.le,?_⟩,⟨witness d j pos,?_⟩,rfl⟩
  · rintro _ ⟨x,hx,rfl⟩
    apply le_of_sq_le_sq _ (norm_nonneg _)
    calc
      _ = (d i)^2 * ‖x‖^2 := by rw [hx,one_pow,mul_one]
      _ ≤ ‖act (diagonal d) x‖^2 := by
        rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,mul_sum]
        apply sum_le_sum
        intro k _
        rw [diagonal_apply,Real.norm_eq_abs, Real.norm_eq_abs,sq_abs,sq_abs,mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le (h k).1 _) (sq_nonneg _)
  · rintro _ ⟨x,hx,rfl⟩
    apply le_of_sq_le_sq _ pos
    calc
      _ ≤ (d j)^2 * ‖x‖^2 := by
        rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,mul_sum]
        apply sum_le_sum
        intro k _
        rw [diagonal_apply,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hp.le.trans (h k).1) (h k).2 _)
          (sq_nonneg _)
      _ = _ := by rw [hx,one_pow,mul_one]

def D : M 2 := diagonal ![300,3]
theorem product : condition D 100 ∧ condition (Dᵀ * D) 10000 ∧ condition D⁻¹ 100 := by
  have eq : Dᵀ * D = diagonal ![(90000:ℝ),9] := by
    rw [D,transpose_diagonal,diagonal_mul_diagonal]
    congr 1
    ext i
    fin_cases i <;> norm_num
  have inv : D⁻¹ = diagonal ![(1/300:ℝ),1/3] := by
    apply Matrix.inv_eq_right_inv
    rw [D,diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.diagonal_apply,Matrix.one_apply]
  rw [eq,inv]
  refine ⟨?_,?_,?_⟩
  · simpa [D] using result ![300,3] 1 0 (by norm_num) (by intro k;fin_cases k <;> norm_num)
  · simpa using result ![90000,9] 1 0 (by norm_num) (by intro k;fin_cases k <;> norm_num)
  · convert result ![1/300,1/3] 0 1 (by norm_num) (by intro k;fin_cases k <;> norm_num) using 1
    norm_num

end
end Arche.Lessons.Astra.ClaimsDevLinNumericOrthogonalErrorCarriedBack2.Stretch
