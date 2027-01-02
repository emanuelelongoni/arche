import Arche.Lessons.Next.N14Fixed.Watching
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Tactic

/-! Quarter turns that spiral in, stay, or spiral out. The plane with its usual distance is `ℂ`,
and `(x, y)` is `x + i y`. -/

namespace Arche.Lessons.Next.N14Fixed.Turning

open Filter Topology Shared Watching

/-- `F (x, y) = (1 - c r²) (-y, x)` with `r² = x² + y²`. -/
def F (c : ℝ) (z : ℂ) : ℂ :=
  ⟨(1 - c * (z.re ^ 2 + z.im ^ 2)) * -z.im, (1 - c * (z.re ^ 2 + z.im ^ 2)) * z.re⟩

/-- The square of the distance from the origin, the height that is watched. -/
theorem sq_dist (z : ℂ) : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

/-- The quarter turn, `(x, y) ↦ (-y, x)`. -/
noncomputable def J : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ Complex.I

theorem J_apply (z : ℂ) : J z = ⟨-z.im, z.re⟩ := by
  apply Complex.ext <;> simp [J]

theorem F_eq (c : ℝ) (z : ℂ) : F c z = (1 - c * (z.re ^ 2 + z.im ^ 2) : ℝ) • J z := by
  rw [J_apply]
  apply Complex.ext <;> simp only [F, Complex.smul_re, Complex.smul_im, smul_eq_mul]

/-- The step changes the distance `r` into `|1 - c r²| r`. -/
theorem norm_F (c : ℝ) (z : ℂ) : ‖F c z‖ = |1 - c * ‖z‖ ^ 2| * ‖z‖ := by
  rw [F_eq, norm_smul, sq_dist, Real.norm_eq_abs]
  simp [J]

theorem F_zero (c : ℝ) : F c 0 = 0 := by simp [F_eq]

theorem continuous_F (c : ℝ) : Continuous (F c) := by
  have h : F c = fun z => (1 - c * (z.re ^ 2 + z.im ^ 2) : ℝ) • J z := funext (F_eq c)
  rw [h]
  have := Complex.continuous_re
  have := Complex.continuous_im
  fun_prop

/-- The derivative at the origin is the quarter turn, for every `c`. -/
theorem deriv_F (c : ℝ) : HasFDerivAt (F c) J 0 := by
  have h : F c = fun z => (1 - c * (z.re ^ 2 + z.im ^ 2) : ℝ) • J z := funext (F_eq c)
  rw [h]
  have hre : DifferentiableAt ℝ (fun z : ℂ => z.re) 0 := Complex.reCLM.differentiableAt
  have him : DifferentiableAt ℝ (fun z : ℂ => z.im) 0 := Complex.imCLM.differentiableAt
  have hg : DifferentiableAt ℝ (fun z : ℂ => 1 - c * (z.re ^ 2 + z.im ^ 2)) 0 := by fun_prop
  have h1 := hg.hasFDerivAt.smul (J.hasFDerivAt (x := 0))
  convert h1 using 1
  ext z
  simp

/-- The matrix of the quarter turn in the coordinates `x, y`. -/
theorem matrix_J : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI (J : ℂ →ₗ[ℝ] ℂ) =
    !![0, -1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [LinearMap.toMatrix_apply, J_apply]

/-- Its eigenvalues are `i` and `-i`. -/
theorem eigenvalues_J :
    spectrum ℂ ((!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ).map ((↑) : ℝ → ℂ)) =
      {Complex.I, -Complex.I} := by
  ext w
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_fin_two]
  have h : w ^ 2 + 1 = (w - Complex.I) * (w + Complex.I) := by
    linear_combination Complex.I_sq
  simp [Matrix.trace_fin_two, Matrix.det_fin_two, Polynomial.IsRoot, h, sub_eq_zero,
    add_eq_zero_iff_eq_neg]

/-- For `c > 0` and `0 < c r² < 2` the height decreases strictly. -/
theorem falls {c : ℝ} {z : ℂ} (h0 : 0 < c * ‖z‖ ^ 2) (h2 : c * ‖z‖ ^ 2 < 2) :
    |1 - c * ‖z‖ ^ 2| < 1 ∧ ‖F c z‖ ^ 2 < ‖z‖ ^ 2 := by
  have h1 : |1 - c * ‖z‖ ^ 2| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
  have hz : 0 < ‖z‖ := by
    rcases (norm_nonneg z).eq_or_lt with h | h
    · rw [← h] at h0; norm_num at h0
    · exact h
  refine ⟨h1, ?_⟩
  rw [norm_F]
  exact pow_lt_pow_left₀ (mul_lt_of_lt_one_left hz h1) (by positivity) two_ne_zero

/-- For `c > 0` the origin is asymptotically stable, by `top.fixed.watching` (b). -/
theorem spirals_in {c : ℝ} (hc : 0 < c) : Stable (F c) 0 ∧ Attracting (F c) 0 := by
  have hs : 0 < √c := Real.sqrt_pos.2 hc
  refine (watching (K := Metric.closedBall 0 (1 / √c)) (V := fun z => ‖z‖ ^ 2) (continuous_F c)
    (F_zero c) (isCompact_closedBall _ _) ⟨1 / √c, by positivity, fun x hx => hx.le⟩
    (by fun_prop) (by simp) fun x _ hx => by have := norm_pos_iff.2 hx; positivity).2 ?_
  intro z hz hz0 _
  have hzn := norm_pos_iff.2 hz0
  have h1 : ‖z‖ ≤ 1 / √c := by simpa using hz
  have h2 : c * ‖z‖ ^ 2 ≤ 1 := by
    have h3 := pow_le_pow_left₀ hzn.le h1 2
    rw [div_pow, one_pow, Real.sq_sqrt hc.le, le_div_iff₀ hc] at h3
    linarith
  exact (falls (by positivity) (by linarith)).2

/-- For `c = 0` the distance is kept. -/
theorem norm_F_zero (z : ℂ) : ‖F 0 z‖ = ‖z‖ := by simp [norm_F]

/-- For `c = 0` the origin is stable, by `top.fixed.watching` (a), and it is not attracting. -/
theorem stays : Stable (F 0) 0 ∧ ¬ Attracting (F 0) 0 := by
  constructor
  · exact (watching (K := Metric.closedBall 0 1) (V := fun z => ‖z‖ ^ 2) (continuous_F 0)
      (F_zero 0) (isCompact_closedBall _ _) ⟨1, one_pos, fun x hx => hx.le⟩
      (by fun_prop) (by simp) fun x _ hx => by have := norm_pos_iff.2 hx; positivity).1
      fun z _ _ => by simp only [norm_F_zero, le_refl]
  · rintro ⟨δ, hδ, h⟩
    have hn : ‖((δ / 2 : ℝ) : ℂ)‖ = δ / 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
    have h1 := (h ((δ / 2 : ℝ) : ℂ) (by rw [dist_zero_right, hn]; linarith)).norm
    have h2 : ∀ n : ℕ, ‖(F 0)^[n] ((δ / 2 : ℝ) : ℂ)‖ = δ / 2 := fun n => by
      induction n with
      | zero => exact hn
      | succ n ih => rw [Function.iterate_succ_apply', norm_F_zero, ih]
    simp only [h2, norm_zero] at h1
    have := tendsto_nhds_unique h1 tendsto_const_nhds
    linarith

/-- For `c < 0` the distance grows by the factor `1 + |c| r²`. -/
theorem norm_F_neg {c : ℝ} (hc : c < 0) (z : ℂ) : ‖F c z‖ = (1 + |c| * ‖z‖ ^ 2) * ‖z‖ := by
  have h : 0 ≤ -c * ‖z‖ ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  rw [norm_F, abs_of_neg hc, abs_of_nonneg (by linarith)]
  ring

/-- The factor is always at least the one at the beginning. -/
theorem grows {c : ℝ} (hc : c < 0) (z : ℂ) (n : ℕ) :
    1 + |c| * ‖z‖ ^ 2 ≤ 1 + |c| * ‖(F c)^[n] z‖ ^ 2 ∧
      (1 + |c| * ‖z‖ ^ 2) ^ n * ‖z‖ ≤ ‖(F c)^[n] z‖ := by
  have hq : 1 ≤ 1 + |c| * ‖z‖ ^ 2 := le_add_of_nonneg_right (by positivity)
  have key : (1 + |c| * ‖z‖ ^ 2) ^ n * ‖z‖ ≤ ‖(F c)^[n] z‖ →
      1 + |c| * ‖z‖ ^ 2 ≤ 1 + |c| * ‖(F c)^[n] z‖ ^ 2 := fun h => by
    have h1 : ‖z‖ ≤ ‖(F c)^[n] z‖ :=
      (le_mul_of_one_le_left (norm_nonneg z) (one_le_pow₀ hq)).trans h
    gcongr
  induction n with
  | zero => simp
  | succ n ih =>
    have h : (1 + |c| * ‖z‖ ^ 2) ^ (n + 1) * ‖z‖ ≤ ‖(F c)^[n + 1] z‖ := by
      rw [Function.iterate_succ_apply', norm_F_neg hc, pow_succ', mul_assoc]
      obtain ⟨-, h2⟩ := ih (fun h => by
        have h1 : ‖z‖ ≤ ‖(F c)^[n] z‖ :=
          (le_mul_of_one_le_left (norm_nonneg z) (one_le_pow₀ hq)).trans h
        gcongr)
      have h1 : ‖z‖ ≤ ‖(F c)^[n] z‖ :=
        (le_mul_of_one_le_left (norm_nonneg z) (one_le_pow₀ hq)).trans h2
      gcongr
    exact ⟨key h, h⟩

/-- For `c < 0` every orbit except that of the origin leaves every bounded set. -/
theorem escapes {c : ℝ} (hc : c < 0) {z : ℂ} (hz : z ≠ 0) :
    Tendsto (fun n : ℕ => ‖(F c)^[n] z‖) atTop atTop := by
  have hz' := norm_pos_iff.2 hz
  have hc' := abs_pos.2 hc.ne
  exact tendsto_atTop_mono (fun n => (grows hc z n).2)
    ((tendsto_pow_atTop_atTop_of_one_lt (lt_add_of_pos_right 1 (by positivity))).atTop_mul_const
      hz')

theorem spirals_out {c : ℝ} (hc : c < 0) : Repelling (F c) 0 := by
  refine ⟨1, one_pos, fun z hz _ => ?_⟩
  obtain ⟨n, h1, h2⟩ :=
    (((escapes hc hz).eventually_ge_atTop 1).and (eventually_ge_atTop 1)).exists
  exact ⟨n, h2, by rwa [dist_zero_right]⟩

/-- `top.fixed.eg-turning`. One and the same derivative, the quarter turn with the eigenvalues
`i` and `-i`, belongs to a point that attracts, to one that only holds and to one that repels. -/
theorem turning :
    (∀ z : ℂ, J z = ⟨-z.im, z.re⟩) ∧
    (∀ c z, F c z = (1 - c * (z.re ^ 2 + z.im ^ 2) : ℝ) • J z) ∧
    (∀ c z, ‖F c z‖ = |1 - c * ‖z‖ ^ 2| * ‖z‖) ∧
    (∀ c, F c 0 = 0 ∧ HasFDerivAt (F c) J 0) ∧
    spectrum ℂ ((LinearMap.toMatrix Complex.basisOneI Complex.basisOneI
      (J : ℂ →ₗ[ℝ] ℂ)).map ((↑) : ℝ → ℂ)) = {Complex.I, -Complex.I} ∧
    (∀ c > 0, (∀ z : ℂ, 0 < c * ‖z‖ ^ 2 → c * ‖z‖ ^ 2 < 2 →
        |1 - c * ‖z‖ ^ 2| < 1 ∧ ‖F c z‖ ^ 2 < ‖z‖ ^ 2) ∧
      Stable (F c) 0 ∧ Attracting (F c) 0) ∧
    ((∀ z, ‖F 0 z‖ = ‖z‖) ∧ Stable (F 0) 0 ∧ ¬ Attracting (F 0) 0) ∧
    (∀ c < 0, (∀ z, ‖F c z‖ = (1 + |c| * ‖z‖ ^ 2) * ‖z‖) ∧
      (∀ z, ∀ n : ℕ, 1 + |c| * ‖z‖ ^ 2 ≤ 1 + |c| * ‖(F c)^[n] z‖ ^ 2) ∧
      (∀ z ≠ 0, Tendsto (fun n : ℕ => ‖(F c)^[n] z‖) atTop atTop) ∧ Repelling (F c) 0) :=
  ⟨J_apply, F_eq, norm_F, fun c => ⟨F_zero c, deriv_F c⟩, by rw [matrix_J, eigenvalues_J],
    fun _ hc => ⟨fun _ => falls, spirals_in hc⟩, ⟨norm_F_zero, stays⟩,
    fun _ hc => ⟨norm_F_neg hc, fun z n => (grows hc z n).1, fun _ hz => escapes hc hz,
      spirals_out hc⟩⟩

end Arche.Lessons.Next.N14Fixed.Turning
