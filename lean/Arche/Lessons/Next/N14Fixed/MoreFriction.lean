import Arche.Lessons.LinearOde.Linearise
import Arche.Lessons.Next.N14Fixed.Equilibrium

/-! # More friction, less rest

The words "stable" and "asymptotically stable" are those of `PlaneFlows/Defs.lean`. -/

namespace Arche.Lessons.Next.N14Fixed.MoreFriction

open Set Filter Topology
open Arche.Lessons.LinearOde

/-- The plane with the Euclidean norm. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The right side of `x' = x - 2y + x²`, `y' = 2x - 3y - d y`. -/
def field (d : ℝ) (z : Plane) : Plane :=
  !₂[z 0 - 2 * z 1 + z 0 ^ 2, 2 * z 0 - 3 * z 1 - d * z 1]

/-- The matrix of Step 1. -/
def J (d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, -2; 2, -3 - d]

/-- `μ` is an eigenvalue of `J d` as a complex matrix. -/
def Eigen (d : ℝ) (μ : ℂ) : Prop :=
  Module.End.HasEigenvalue ((J d).map ((↑) : ℝ → ℂ)).mulVecLin μ

/-- Step 1: the derivative at `0` is the matrix `J d`. -/
lemma deriv_field (d : ℝ) :
    HasFDerivAt (field d) (Matrix.toEuclideanLin (J d)).toContinuousLinearMap 0 := by
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
  simp only [hasFDerivWithinAt_univ]
  have c (i : Fin 2) : HasFDerivAt (fun z : Plane => z i) (EuclideanSpace.proj (𝕜 := ℝ) i) 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  intro i
  fin_cases i
  · refine (((c 0).sub ((c 1).const_mul 2)).add ((c 0).pow 2)).congr_fderiv ?_
    ext v
    simp [J, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]
    ring
  · refine ((((c 0).const_mul 2).sub ((c 1).const_mul 3)).sub ((c 1).const_mul d)).congr_fderiv ?_
    ext v
    simp [J, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]
    ring

lemma smooth (d : ℝ) : ContDiffOn ℝ 1 (field d) univ := by
  rw [contDiffOn_univ, contDiff_euclidean]
  have c (i : Fin 2) : ContDiff ℝ 1 fun z : Plane => z i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  intro i
  fin_cases i
  · exact ((c 0).sub (contDiff_const.mul (c 1))).add ((c 0).pow 2)
  · exact ((contDiff_const.mul (c 0)).sub (contDiff_const.mul (c 1))).sub (contDiff_const.mul (c 1))

lemma field_zero (d : ℝ) : field d 0 = 0 := by
  ext i
  fin_cases i <;> simp [field]

/-- Step 1: the trace is `-2 - d` and the determinant is `1 - d`. -/
lemma trace_det (d : ℝ) : (J d).trace = -2 - d ∧ (J d).det = 1 - d := by
  constructor
  · simp [J, Matrix.trace_fin_two]; ring
  · simp [J, Matrix.det_fin_two]; ring

/-- The eigenvalues are the zeros of `t² - (trace) t + det`. -/
lemma eigen_iff (d : ℝ) (μ : ℂ) : Eigen d μ ↔ μ ^ 2 + (2 + d) * μ + (1 - d) = 0 := by
  rw [Eigen, ← FittingNorm.eig_matrix, FittingNorm.Eig, Matrix.charpoly_mulVecLin,
    Matrix.charpoly_fin_two, (trace_det d).1, (trace_det d).2]
  simp only [map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
  simp only [Complex.coe_algebraMap]
  push_cast
  constructor <;> intro h <;> linear_combination h

/-- Step 2: for `0 ≤ d < 1` the sum of the eigenvalues is negative and their product is positive, so
the real parts are negative. -/
lemma step2 {d : ℝ} (h0 : 0 ≤ d) (h1 : d < 1) {μ : ℂ} (hμ : Eigen d μ) : μ.re < 0 := by
  rw [eigen_iff] at hμ
  have re := congrArg Complex.re hμ
  have im := congrArg Complex.im hμ
  simp [sq] at re im
  rcases eq_or_ne μ.im 0 with h | h
  · -- a real eigenvalue
    rw [h] at re
    by_contra! hn
    nlinarith [mul_nonneg hn hn, mul_nonneg h0 hn]
  · -- two conjugate ones: the real part is half the sum
    have : 2 * μ.re + (2 + d) = 0 := mul_right_cancel₀ h (by linear_combination im)
    linarith

/-- Step 3: for `d > 1` the product is negative, and one eigenvalue is real and positive. -/
lemma step3 {d : ℝ} (h1 : 1 < d) : ∃ μ : ℂ, Eigen d μ ∧ 0 < μ.re := by
  have hs : 0 ≤ (2 + d) ^ 2 - 4 * (1 - d) := by nlinarith
  have hq := Real.sq_sqrt hs
  have hlt : 2 + d < √((2 + d) ^ 2 - 4 * (1 - d)) :=
    Real.lt_sqrt_of_sq_lt (by linarith)
  refine ⟨(((-(2 + d) + √((2 + d) ^ 2 - 4 * (1 - d))) / 2 : ℝ) : ℂ), ?_, ?_⟩
  · rw [eigen_iff]
    norm_cast
    linear_combination hq / 4
  · rw [Complex.ofReal_re]
    linarith

/-- `ana.ode.linearise` in the words of `ana.plane-flows.flow`: if all eigenvalues have negative real
parts, `0` is asymptotically stable. -/
lemma asymp {d : ℝ} (h : ∀ μ, Eigen d μ → μ.re < 0) : PlaneFlows.AsympStable (field d) univ 0 := by
  have hJ : Linearise.jacobian (field d) = J d := by
    ext i j
    rw [Linearise.jacobian, Matrix.of_apply, (deriv_field d).fderiv]
    simp [Matrix.toLpLin_apply]
  have hN : Stability.Negative (Stability.complex (Linearise.jacobian (field d))) := by
    rintro μ ⟨v, v0, hv⟩
    rw [hJ] at hv
    exact h μ (Module.End.hasEigenvalue_of_hasEigenvector
      (Module.End.hasEigenvector_iff.2 ⟨Module.End.mem_eigenspace_iff.2 hv, v0⟩))
  obtain ⟨δ, hδ, C, hC, β, hβ, ex, est⟩ :=
    Linearise.linearise isOpen_univ (mem_univ 0) (smooth d) (field_zero d) hN
  have bound (x : ℝ → Plane) (hx : PlaneFlows.IsSol (field d) univ x (Ici 0)) (h0 : ‖x 0‖ ≤ δ) (t : ℝ)
      (ht : 0 ≤ t) : ‖x t‖ ≤ C * Real.exp (-(β * t)) * ‖x 0‖ :=
    (est (Ici 0) x ordConnected_Ici self_mem_Ici hx h0).1 t ht ht
  refine ⟨⟨⟨mem_univ 0, field_zero d⟩, fun ε hε => ⟨min δ (ε / C), by positivity, ?_⟩⟩, δ, hδ, ?_⟩
  · intro y _ hy
    rw [sub_zero] at hy
    obtain ⟨x, rfl, hx⟩ := ex y (hy.le.trans (min_le_left _ _))
    refine ⟨x, hx, rfl, fun t ht => ?_⟩
    rw [sub_zero]
    have he : Real.exp (-(β * t)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    calc ‖x t‖ ≤ C * Real.exp (-(β * t)) * ‖x 0‖ := bound x hx (hy.le.trans (min_le_left _ _)) t ht
      _ ≤ C * 1 * ‖x 0‖ := by gcongr
      _ < ε := by
        rw [mul_one, mul_comm, ← lt_div_iff₀ hC]
        exact hy.trans_le (min_le_right _ _)
  · intro x hx h0
    rw [sub_zero] at h0
    refine squeeze_zero_norm' ((eventually_ge_atTop 0).mono fun t ht => bound x hx h0.le t ht) ?_
    have h1 : Tendsto (fun t : ℝ => Real.exp (-(β * t))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hβ)
    simpa using (h1.const_mul C).mul_const ‖x 0‖

/-- Certifies `x.top.fixed.more-friction.solution`. The matrix `J d` is the derivative at `0`.
(a) For `d = 0` the only eigenvalue is `-1`, and `0` is asymptotically stable. (b) For `0 ≤ d < 1` all
eigenvalues have negative real parts and `0` is asymptotically stable; for `d > 1` an eigenvalue has a
positive real part and `0` is not stable; for `d = 1` the eigenvalues are `0` and `-3`, so that neither
condition on the eigenvalues holds. -/
theorem more_friction :
    (∀ d, HasFDerivAt (field d) (Matrix.toEuclideanLin (J d)).toContinuousLinearMap 0) ∧
    ((∀ μ, Eigen 0 μ ↔ μ = -1) ∧ PlaneFlows.AsympStable (field 0) univ 0) ∧
    (∀ d, 0 ≤ d → d < 1 →
      (∀ μ, Eigen d μ → μ.re < 0) ∧ PlaneFlows.AsympStable (field d) univ 0) ∧
    (∀ d, 1 < d → (∃ μ, Eigen d μ ∧ 0 < μ.re) ∧ ¬ PlaneFlows.Stable (field d) univ 0) ∧
    ((∀ μ, Eigen 1 μ ↔ μ = 0 ∨ μ = -3) ∧
      (¬ ∀ μ, Eigen 1 μ → μ.re < 0) ∧ ¬ ∃ μ, Eigen 1 μ ∧ 0 < μ.re) := by
  have b (d : ℝ) (h0 : 0 ≤ d) (h1 : d < 1) :
      (∀ μ, Eigen d μ → μ.re < 0) ∧ PlaneFlows.AsympStable (field d) univ 0 :=
    ⟨fun _ => step2 h0 h1, asymp fun _ => step2 h0 h1⟩
  -- Step 4
  have e1 (μ : ℂ) : Eigen 1 μ ↔ μ = 0 ∨ μ = -3 := by
    rw [eigen_iff, ← sub_eq_zero (b := (-3 : ℂ)), ← mul_eq_zero]
    push_cast
    constructor <;> intro h <;> linear_combination h
  refine ⟨deriv_field, ⟨fun μ => ?_, (b 0 le_rfl one_pos).2⟩, b, fun d hd => ⟨step3 hd, ?_⟩, e1,
    fun h => ?_, ?_⟩
  · rw [eigen_iff, ← sub_eq_zero (b := (-1 : ℂ)), ← sq_eq_zero_iff (a := μ - -1)]
    push_cast
    constructor <;> intro h <;> linear_combination h
  · refine Equilibrium.equilibrium_matrix isOpen_univ (smooth d) (mem_univ 0) (field_zero d) (J d) ?_
      (step3 hd)
    rw [(deriv_field d).fderiv]
    rfl
  · simpa using h 0 ((e1 0).2 (.inl rfl))
  · rintro ⟨μ, hμ, hre⟩
    rcases (e1 μ).1 hμ with rfl | rfl <;> norm_num at hre

end Arche.Lessons.Next.N14Fixed.MoreFriction
