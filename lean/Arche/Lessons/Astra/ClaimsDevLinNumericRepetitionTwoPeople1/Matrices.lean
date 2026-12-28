import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLinNumericRepetitionTwoPeople1.Matrices

open Matrix
noncomputable section

abbrev Two := Matrix (Fin 2) (Fin 2) ℝ

def slow : Two := !![1,0.99;0.99,1]
def jacobi : Two := !![0,-0.99;-0.99,0]
def seidel : Two := !![0,-0.99;0,0.9801]

def eigen (G : Two) (t : ℂ) :=
  ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ G.map Complex.ofReal *ᵥ v = t • v

lemma test (G : Two) (t : ℂ) : eigen G t ↔ (G.map Complex.ofReal - t • 1).det = 0 := by
  rw [← exists_mulVec_eq_zero_iff]
  simp only [eigen, sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]

/-- For arbitrary right sides, Jacobi uses both old coordinates and Seidel
uses the newly computed first coordinate in the second equation. -/
theorem slow_pair :
    (∀ a b x y : ℝ,
      let u := (a - slow 0 1 * y) / slow 0 0
      ![u, (b - slow 1 0 * x) / slow 1 1] = jacobi *ᵥ ![x,y] + ![a,b] ∧
      ![u, (b - slow 1 0 * u) / slow 1 1] = seidel *ᵥ ![x,y] + ![a,b-0.99*a]) ∧
    (∀ t : ℂ, eigen jacobi t ↔ t = 0.99 ∨ t = -0.99) ∧
    (∀ t : ℂ, eigen seidel t ↔ t = 0.9801 ∨ t = 0) := by
  refine ⟨?_,?_,?_⟩
  · intro a b x y
    dsimp only
    constructor <;> ext i <;> fin_cases i <;> norm_num [slow,jacobi,seidel] <;> ring
  · intro t
    rw [test, show (jacobi.map Complex.ofReal - t • 1).det = (t-0.99)*(t- -0.99) by
      norm_num [det_fin_two,jacobi]; ring, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  · intro t
    rw [test, show (seidel.map Complex.ofReal - t • 1).det = (t-0.9801)*t by
      norm_num [det_fin_two,seidel]; ring, mul_eq_zero, sub_eq_zero]

def G : Two := !![1/2,100;0,1/2]

lemma image (n : ℕ) :
    G^n *ᵥ ![0,1] = ![(1/2:ℝ)^n * (200*n),(1/2:ℝ)^n] := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← mulVec_mulVec, ih]
    ext i
    fin_cases i <;> simp [G,pow_succ]
    ring

theorem hump :
    G *ᵥ ![0,1] = ![100,1/2] ∧
    G^2 *ᵥ ![0,1] = ![100,1/4] ∧
    G^3 *ᵥ ![0,1] = ![75,1/8] ∧
    ‖(WithLp.toLp 2 (G^20 *ᵥ ![0,1]) : EuclideanSpace ℝ (Fin 2))‖ < 0.004 := by
  refine ⟨?_,?_,?_,?_⟩
  · ext i; fin_cases i <;> norm_num [G]
  · rw [image]; norm_num
  · rw [image]; norm_num
  · rw [image, ← sq_lt_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.norm_sq_eq]
    norm_num [Fin.sum_univ_succ]

def doors : Matrix (Fin 3) (Fin 3) ℝ := !![0,1/2,0;1/2,0,1/2;0,1/2,0]

/-- The norm on ordinary function triples is the maximum absolute entry. -/
theorem walk :
    (∀ x y z : ℝ, (x = y/2 ∧ y = (x+z)/2 ∧ z = (y+8)/2) ↔ x = 2 ∧ y = 4 ∧ z = 6) ∧
    (∀ i, ∑ j, (doors^2) i j = 1/2) ∧
    ∀ z : Fin 3 → ℝ, ‖doors^2 *ᵥ z‖ ≤ ‖z‖/2 := by
  have rows (i : Fin 3) : ∑ j, (doors^2) i j = 1/2 := by
    fin_cases i <;> norm_num [pow_two,doors,Matrix.mul_apply,Fin.sum_univ_succ]
  refine ⟨by intros; grind, rows, ?_⟩
  intro z
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  change ‖∑ j, (doors^2) i j * z j‖ ≤ _
  calc
    _ ≤ ∑ j, ‖(doors^2) i j * z j‖ := norm_sum_le _ (fun j => (doors^2) i j * z j)
    _ ≤ ∑ j, (doors^2) i j * ‖z‖ := by
      apply Finset.sum_le_sum
      intro j _
      have h : 0 ≤ (doors^2) i j := by
        have nn (a b) : 0 ≤ doors a b := by fin_cases a <;> fin_cases b <;> norm_num [doors]
        rw [pow_two,Matrix.mul_apply]
        exact Finset.sum_nonneg fun k _ => mul_nonneg (nn i k) (nn k j)
      rw [norm_mul, Real.norm_of_nonneg h]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm z j) h
    _ = ‖z‖/2 := by rw [← Finset.sum_mul, rows]; ring

end
end Arche.Lessons.Astra.ClaimsDevLinNumericRepetitionTwoPeople1.Matrices
