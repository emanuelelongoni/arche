import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic
open Matrix Filter Topology Real
noncomputable section
namespace Arche.Lessons.Control.FalseEigenvalues

/-- The claim refuted: frozen eigenvalues bounded away from the axis force decay. The complex
eigenvalues are the zeros of the characteristic polynomial. -/
def Claim : Prop :=
  ∀ (n : ℕ) (A : ℝ → Matrix (Fin n) (Fin n) ℝ),
    (∀ i j, ContinuousOn (fun t => A t i j) (Set.Ici 0)) →
    (∃ α > 0, ∀ t ≥ 0, ∀ z : ℂ, Polynomial.aeval z (A t).charpoly = 0 → z.re ≤ -α) →
    ∀ x : ℝ → Fin n → ℝ, (∀ t ≥ 0, HasDerivWithinAt x (A t *ᵥ x t) (Set.Ici 0) t) →
      Tendsto x atTop (𝓝 0)

/-- The matrix of Markus and Yamabe. -/
def A (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-1 + 3/2 * cos t ^ 2, 1 - 3/2 * sin t * cos t;
     -1 - 3/2 * sin t * cos t, -1 + 3/2 * sin t ^ 2]

/-- The solution that grows. -/
def x (t : ℝ) : Fin 2 → ℝ := exp (t/2) • ![-cos t, sin t]

lemma trace (t : ℝ) : (A t).trace = -(1/2) := by
  simp only [A, trace_fin_two_of]
  linear_combination (3/2) * sin_sq_add_cos_sq t

lemma det (t : ℝ) : (A t).det = 1/2 := by
  simp only [A, det_fin_two_of]
  linear_combination (-3/2) * sin_sq_add_cos_sq t

/-- The eigenvalues are the zeros of a fixed quadratic polynomial. -/
lemma eigenvalues (t : ℝ) (z : ℂ) : Polynomial.aeval z (A t).charpoly = 0 ↔
    z = (-1 + Complex.I * (√7 : ℝ)) / 4 ∨ z = (-1 - Complex.I * (√7 : ℝ)) / 4 := by
  have h7 : ((√7 : ℝ) : ℂ)^2 = 7 := by
    rw [← Complex.ofReal_pow, sq_sqrt (by norm_num)]; norm_num
  have fac : Polynomial.aeval z (A t).charpoly =
      (z - (-1 + Complex.I * (√7 : ℝ)) / 4) * (z - (-1 - Complex.I * (√7 : ℝ)) / 4) := by
    rw [charpoly_fin_two, trace, det]
    simp only [map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    simp only [Complex.coe_algebraMap]
    push_cast
    linear_combination (-1/16) * h7 + (1/16) * ((√7 : ℝ) : ℂ)^2 * Complex.I_sq
  rw [fac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

lemma realPart (t : ℝ) (z : ℂ) (h : Polynomial.aeval z (A t).charpoly = 0) : z.re = -(1/4) := by
  rcases (eigenvalues t z).mp h with rfl | rfl <;> simp <;> norm_num

/-- The product `A(t)x(t)`, component by component. -/
lemma product (t : ℝ) : A t *ᵥ x t =
    exp (t/2) • ![-(1/2) * cos t + sin t, cos t + 1/2 * sin t] := by
  rw [x, mulVec_smul]
  congr 1
  ext i
  fin_cases i
  · simp [A, mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination (-3/2 * cos t) * sin_sq_add_cos_sq t
  · simp [A, mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination (3/2 * sin t) * sin_sq_add_cos_sq t

lemma solution (t : ℝ) : HasDerivAt x (A t *ᵥ x t) t := by
  rw [product]; refine hasDerivAt_pi.mpr ?_
  have e : HasDerivAt (fun s : ℝ => exp (s/2)) (exp (t/2) * (1/2)) t :=
    ((hasDerivAt_id' t).div_const 2).exp
  intro i
  fin_cases i
  · change HasDerivAt (fun s => exp (s/2) * -cos s) (exp (t/2) * (-(1/2) * cos t + sin t)) t
    convert e.fun_mul (hasDerivAt_cos t).fun_neg using 1
    ring
  · change HasDerivAt (fun s => exp (s/2) * sin s) (exp (t/2) * (cos t + 1/2 * sin t)) t
    convert e.fun_mul (hasDerivAt_sin t) using 1
    ring

lemma size (t : ℝ) : ‖WithLp.toLp 2 (x t)‖ = exp (t/2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [x, Pi.smul_apply, smul_eq_mul, cons_val_zero, cons_val_one, norm_eq_abs, sq_abs]
  rw [show (exp (t/2) * -cos t)^2 + (exp (t/2) * sin t)^2 = exp (t/2)^2 by
    linear_combination exp (t/2)^2 * sin_sq_add_cos_sq t, sqrt_sq (exp_pos _).le]

/-- ana.control.false-eigenvalues.witness. The matrix of Markus and Yamabe has the constant
eigenvalues `(-1 ± i√7)/4`, and a solution of norm `e^{t/2}`; so the claim is false. -/
theorem witness :
    (∀ i j, Continuous fun t => A t i j) ∧
    (∀ t, (A t).trace = -(1/2) ∧ (A t).det = 1/2) ∧
    (∀ t (z : ℂ), Polynomial.aeval z (A t).charpoly = 0 ↔
      z = (-1 + Complex.I * (√7 : ℝ)) / 4 ∨ z = (-1 - Complex.I * (√7 : ℝ)) / 4) ∧
    (∀ t (z : ℂ), Polynomial.aeval z (A t).charpoly = 0 → z.re = -(1/4)) ∧
    (∀ t, HasDerivAt x (A t *ᵥ x t) t) ∧
    (∀ t, ‖WithLp.toLp 2 (x t)‖ = exp (t/2)) ∧
    Tendsto (fun t => ‖WithLp.toLp 2 (x t)‖) atTop atTop ∧ ¬ Claim := by
  have cont : ∀ i j, Continuous fun t => A t i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [A] <;> fun_prop
  have grow : Tendsto (fun t => ‖WithLp.toLp 2 (x t)‖) atTop atTop := by
    simp only [size]
    exact tendsto_exp_atTop.comp (tendsto_id.atTop_div_const (by norm_num))
  refine ⟨cont, fun t => ⟨trace t, det t⟩, eigenvalues, realPart, solution, size, grow, ?_⟩
  intro claim
  have lim := claim 2 A (fun i j => (cont i j).continuousOn)
    ⟨1/4, by norm_num, fun t _ z hz => (realPart t z hz).le⟩ x
    (fun t _ => (solution t).hasDerivWithinAt)
  have lim' := ((PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).tendsto 0).comp lim |>.norm
  exact not_tendsto_nhds_of_tendsto_atTop grow _ lim'

end Arche.Lessons.Control.FalseEigenvalues
