import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic

/-!
Coupled oscillators, `H(q, p) = ½|p|² + ½ qᵀKq`: all motions, their energy, and the area that
each component surrounds.
-/

open Set Matrix Real MeasureTheory
open scoped RealInnerProductSpace Gradient

namespace Arche.Lessons.Mechanics.Oscillators

variable {n : ℕ}

/-- The Euclidean space `ℝⁿ`. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- `Kq`. -/
def act (K : Matrix (Fin n) (Fin n) ℝ) (q : E n) : E n := WithLp.toLp 2 (K *ᵥ q.ofLp)

/-- `H(q, p) = ½|p|² + ½ qᵀKq`. -/
noncomputable def H (K : Matrix (Fin n) (Fin n) ℝ) (q p : E n) : ℝ :=
  1 / 2 * ‖p‖ ^ 2 + 1 / 2 * (q.ofLp ⬝ᵥ (K *ᵥ q.ofLp))

/-- Hamilton's equations `q' = H_p`, `p' = -H_q` for all times. -/
def Solves (K : Matrix (Fin n) (Fin n) ℝ) (q p : ℝ → E n) : Prop :=
  ∀ t, HasDerivAt q (∇ (fun y => H K (q t) y) (p t)) t ∧
    HasDerivAt p (-∇ (fun x => H K x (p t)) (q t)) t

/-- Orthonormal eigenvectors `e_j` of `K` with the eigenvalues `ω_j²`, `ω_j > 0`. -/
structure Eigen (K : Matrix (Fin n) (Fin n) ℝ) (e : OrthonormalBasis (Fin n) ℝ (E n))
    (ω : Fin n → ℝ) : Prop where
  pos : ∀ j, 0 < ω j
  eq : ∀ j, act K (e j) = ω j ^ 2 • e j

/-- A symmetric positive definite matrix has such eigenvectors (the spectral theorem). -/
lemma exists_eigen {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosDef) : ∃ e ω, Eigen K e ω := by
  refine ⟨hK.isHermitian.eigenvectorBasis, fun j => √(hK.isHermitian.eigenvalues j),
    fun j => sqrt_pos.mpr (hK.eigenvalues_pos j), fun j => ?_⟩
  rw [sq_sqrt (hK.eigenvalues_pos j).le, act, hK.isHermitian.mulVec_eigenvectorBasis]
  rfl

variable {K : Matrix (Fin n) (Fin n) ℝ} {e : OrthonormalBasis (Fin n) ℝ (E n)} {ω : Fin n → ℝ}

lemma inner_act (x y : E n) : ⟪x, act K y⟫ = x.ofLp ⬝ᵥ (K *ᵥ y.ofLp) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rfl

lemma act_symm (hK : Kᵀ = K) (x y : E n) : ⟪x, act K y⟫ = ⟪act K x, y⟫ := by
  rw [real_inner_comm y, inner_act, inner_act, dotProduct_mulVec, ← mulVec_transpose, hK,
    dotProduct_comm]

lemma act_add (x y : E n) : act K (x + y) = act K x + act K y := by
  simp [act, mulVec_add]

lemma act_smul (a : ℝ) (x : E n) : act K (a • x) = a • act K x := by
  simp [act, mulVec_smul]

/-- `K` as a continuous linear map. -/
noncomputable def actL (K : Matrix (Fin n) (Fin n) ℝ) : E n →L[ℝ] E n :=
  LinearMap.toContinuousLinearMap { toFun := act K, map_add' := act_add, map_smul' := act_smul }

/-- `H_p = p`. -/
lemma gradient_p (q p : E n) : ∇ (fun y => H K q y) p = p := by
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  have h := (((hasStrictFDerivAt_norm_sq p).hasFDerivAt).const_mul (1 / 2)).add_const
    (1 / 2 * (q.ofLp ⬝ᵥ (K *ᵥ q.ofLp)))
  refine h.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
  simp

/-- `H_q = Kq`, since `K` is symmetric. -/
lemma gradient_q (hK : Kᵀ = K) (q p : E n) : ∇ (fun x => H K x p) q = act K q := by
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  have d : HasFDerivAt (fun x : E n => ⟪x, act K x⟫) _ q :=
    (hasFDerivAt_id q).inner ℝ (actL K).hasFDerivAt
  have h := (d.const_mul (1 / 2)).const_add (1 / 2 * ‖p‖ ^ 2)
  have f : (fun x => H K x p) = fun x => 1 / 2 * ‖p‖ ^ 2 + 1 / 2 * ⟪x, act K x⟫ := by
    funext x
    rw [H, inner_act]
  rw [f]
  refine h.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
  have s : ⟪q, act K w⟫ = ⟪act K q, w⟫ := act_symm hK q w
  have s' : ⟪w, act K q⟫ = ⟪act K q, w⟫ := real_inner_comm _ _
  change 1 / 2 * (⟪q, act K w⟫ + ⟪w, act K q⟫) = ⟪act K q, w⟫
  rw [s, s']
  ring

/-- The equations are `q' = p`, `p' = -Kq`. -/
lemma solves_iff (hK : Kᵀ = K) {q p : ℝ → E n} :
    Solves K q p ↔ ∀ t, HasDerivAt q (p t) t ∧ HasDerivAt p (-act K (q t)) t := by
  simp only [Solves, gradient_p, gradient_q hK]

/-! ### Step 1: one component -/

/-- The solutions of `x' = y`, `y' = -ω²x`: the point `(ωx, y)`, turned back by the angle `ωt`,
stands still. -/
lemma harmonic {w : ℝ} (hw : 0 < w) {x y : ℝ → ℝ} (dx : ∀ t, HasDerivAt x (y t) t)
    (dy : ∀ t, HasDerivAt y (-(w ^ 2 * x t)) t) :
    ∃ A α : ℝ, 0 ≤ A ∧ ∀ t, x t = A * cos (w * t + α) ∧ y t = -(w * A * sin (w * t + α)) := by
  have dc : ∀ t, HasDerivAt (fun s => cos (w * s)) (-sin (w * t) * w) t := fun t => by
    simpa using ((hasDerivAt_id' t).const_mul w).cos
  have ds : ∀ t, HasDerivAt (fun s => sin (w * s)) (cos (w * t) * w) t := fun t => by
    simpa using ((hasDerivAt_id' t).const_mul w).sin
  have du : ∀ t, HasDerivAt (fun s => w * x s * cos (w * s) - y s * sin (w * s)) 0 t := fun t => by
    refine ((((dx t).const_mul w).mul (dc t)).sub ((dy t).mul (ds t))).congr_deriv ?_
    ring
  have dv : ∀ t, HasDerivAt (fun s => w * x s * sin (w * s) + y s * cos (w * s)) 0 t := fun t => by
    refine ((((dx t).const_mul w).mul (ds t)).add ((dy t).mul (dc t))).congr_deriv ?_
    ring
  have fixed : ∀ {g : ℝ → ℝ}, (∀ t, HasDerivAt g 0 t) → ∀ t, g t = g 0 := fun d t =>
    is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt) (fun s => (d s).deriv) t 0
  -- amplitude and phase
  let z : ℂ := ⟨x 0, -(y 0 / w)⟩
  refine ⟨‖z‖, z.arg, norm_nonneg _, fun t => ?_⟩
  have u := fixed du t
  have v := fixed dv t
  simp only [mul_zero, cos_zero, sin_zero, mul_one, sub_zero, zero_add] at u v
  have re : ‖z‖ * cos z.arg = x 0 := Complex.norm_mul_cos_arg z
  have im : ‖z‖ * sin z.arg = -(y 0 / w) := Complex.norm_mul_sin_arg z
  have im' : w * (‖z‖ * sin z.arg) = -y 0 := by
    rw [im]
    field_simp
  have one := sin_sq_add_cos_sq (w * t)
  constructor
  · rw [cos_add]
    refine mul_left_cancel₀ hw.ne' ?_
    linear_combination cos (w * t) * u + sin (w * t) * v - w * x t * one -
      w * cos (w * t) * re + sin (w * t) * im'
  · rw [sin_add]
    linear_combination -sin (w * t) * u + cos (w * t) * v - y t * one +
      w * sin (w * t) * re + cos (w * t) * im'

/-! ### Step 1: all components -/

/-- `∑ A_j cos(θ_j) e_j`. -/
noncomputable def place (e : OrthonormalBasis (Fin n) ℝ (E n)) (A θ : Fin n → ℝ) : E n :=
  ∑ j, (A j * cos (θ j)) • e j

/-- `-∑ ω_j A_j sin(θ_j) e_j`. -/
noncomputable def momentum (e : OrthonormalBasis (Fin n) ℝ (E n)) (ω A θ : Fin n → ℝ) : E n :=
  -∑ j, (ω j * A j * sin (θ j)) • e j

lemma act_sum (he : Eigen K e ω) (c : Fin n → ℝ) :
    act K (∑ j, c j • e j) = ∑ j, (ω j ^ 2 * c j) • e j := by
  change actL K _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul]
  change c j • act K (e j) = _
  rw [he.eq, smul_smul, mul_comm]

/-- Part (a): these are the motions. -/
lemma motions (hK : Kᵀ = K) (he : Eigen K e ω) {q p : ℝ → E n} : Solves K q p ↔
    ∃ A α : Fin n → ℝ, (∀ j, 0 ≤ A j) ∧ ∀ t, q t = place e A (fun j => ω j * t + α j) ∧
      p t = momentum e ω A (fun j => ω j * t + α j) := by
  rw [solves_iff hK]
  constructor
  · intro h
    have dx : ∀ j t, HasDerivAt (fun s => ⟪e j, q s⟫) ⟪e j, p t⟫ t := fun j t => by
      simpa using (hasDerivAt_const t (e j)).inner ℝ (h t).1
    have dy : ∀ j t, HasDerivAt (fun s => ⟪e j, p s⟫) (-(ω j ^ 2 * ⟪e j, q t⟫)) t := fun j t => by
      refine ((hasDerivAt_const t (e j)).inner ℝ (h t).2).congr_deriv ?_
      rw [inner_neg_right, act_symm hK, he.eq, real_inner_smul_left, inner_zero_left, add_zero]
    choose A α hA hα using fun j => harmonic (he.pos j) (dx j) (dy j)
    refine ⟨A, α, hA, fun t => ⟨?_, ?_⟩⟩
    · conv_lhs => rw [← e.sum_repr (q t)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [e.repr_apply_apply, (hα j t).1]
    · conv_lhs => rw [← e.sum_repr (p t)]
      rw [momentum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [e.repr_apply_apply, (hα j t).2, neg_smul]
  · rintro ⟨A, α, -, h⟩ t
    obtain rfl : q = fun t => place e A fun j => ω j * t + α j := funext fun t => (h t).1
    obtain rfl : p = fun t => momentum e ω A fun j => ω j * t + α j := funext fun t => (h t).2
    have dθ : ∀ j, HasDerivAt (fun s => ω j * s + α j) (ω j) t := fun j => by
      simpa using ((hasDerivAt_id' t).const_mul (ω j)).add_const (α j)
    constructor
    · have d := HasDerivAt.fun_sum (u := Finset.univ) fun j (_ : j ∈ Finset.univ) =>
        ((dθ j).cos.const_mul (A j)).smul_const (e j)
      refine HasDerivAt.congr_deriv d ?_
      simp only [momentum]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← neg_smul]
      congr 1
      ring
    · have d := (HasDerivAt.fun_sum (u := Finset.univ) fun j (_ : j ∈ Finset.univ) =>
        ((dθ j).sin.const_mul (ω j * A j)).smul_const (e j)).neg
      refine HasDerivAt.congr_deriv d ?_
      simp only [place]
      rw [act_sum he]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      ring

lemma coord (c : Fin n → ℝ) (j : Fin n) : ⟪e j, ∑ i, c i • e i⟫ = c j := by
  rw [inner_sum, Finset.sum_eq_single j]
  · rw [real_inner_smul_right, real_inner_self_eq_norm_sq, e.norm_eq_one]
    ring
  · intro i _ hi
    rw [real_inner_smul_right, e.inner_eq_zero hi.symm, mul_zero]
  · simp

/-- The energy is `∑ ω_j I_j` with `I_j = ½ ω_j A_j²`. -/
lemma energy (he : Eigen K e ω) (A θ : Fin n → ℝ) :
    H K (place e A θ) (momentum e ω A θ) = ∑ j, ω j * (1 / 2 * ω j * A j ^ 2) := by
  have sums : ∀ c c' : Fin n → ℝ, ⟪∑ j, c j • e j, ∑ j, c' j • e j⟫ = ∑ j, c j * c' j := by
    intro c c'
    rw [sum_inner]
    exact Finset.sum_congr rfl fun j _ => by rw [real_inner_smul_left, coord]
  rw [H, ← inner_act, place, act_sum he, momentum, norm_neg, ← real_inner_self_eq_norm_sq, sums,
    sums, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  linear_combination 1 / 2 * ω j ^ 2 * A j ^ 2 * sin_sq_add_cos_sq (θ j)

/-! ### Step 1: the area -/

/-- The point `(A cos(ωt+α), -ωA sin(ωt+α))` runs on the whole ellipse with the half axes `A`
and `ωA`. -/
lemma ellipse_curve {w A : ℝ} (hw : 0 < w) (hA : 0 ≤ A) (α : ℝ) :
    range (fun t => ((A * cos (w * t + α), -(w * A * sin (w * t + α))) : ℝ × ℝ)) =
      {z | (w * z.1) ^ 2 + z.2 ^ 2 = (w * A) ^ 2} := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨t, h⟩
    simp only [Prod.mk.injEq] at h
    rw [mem_ofPred_eq, ← h.1, ← h.2]
    linear_combination (w * A) ^ 2 * sin_sq_add_cos_sq (w * t + α)
  · intro h
    simp only [mem_ofPred_eq] at h
    let z : ℂ := ⟨w * x, -y⟩
    have nz : ‖z‖ = w * A := by
      have : ‖z‖ ^ 2 = (w * A) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, ← h]
        simp only [z]
        ring
      exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp this
    have re : ‖z‖ * cos z.arg = w * x := Complex.norm_mul_cos_arg z
    have im : ‖z‖ * sin z.arg = -y := Complex.norm_mul_sin_arg z
    refine ⟨(z.arg - α) / w, ?_⟩
    have : w * ((z.arg - α) / w) + α = z.arg := by
      field_simp
      ring
    simp only [this, Prod.mk.injEq]
    rw [nz] at re im
    constructor
    · refine mul_left_cancel₀ hw.ne' ?_
      linear_combination re
    · linear_combination -im

/-- The ellipse with the half axes `A` and `ωA` surrounds the area `πωA²`. -/
lemma ellipse_area {w A : ℝ} (hw : 0 < w) (hA : 0 ≤ A) :
    volume {z : ℝ × ℝ | (w * z.1) ^ 2 + z.2 ^ 2 ≤ (w * A) ^ 2} =
      ENNReal.ofReal (2 * π * (1 / 2 * w * A ^ 2)) := by
  have r : 0 ≤ w * A := by positivity
  -- the disc of the radius `ωA`
  have disc : volume {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 ≤ (w * A) ^ 2} =
      ENNReal.ofReal (π * (w * A) ^ 2) := by
    have e : Metric.closedBall (0 : ℂ) (w * A) = Complex.measurableEquivRealProd ⁻¹'
        {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 ≤ (w * A) ^ 2} := by
      ext z
      rw [mem_closedBall_zero_iff, ← sq_le_sq₀ (norm_nonneg _) r, Complex.sq_norm,
        Complex.normSq_apply]
      simp [Complex.measurableEquivRealProd_apply, sq]
    rw [← Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv, ← e,
      Complex.volume_closedBall, mul_comm, ENNReal.ofReal_mul pi_nonneg, ENNReal.ofReal_pow r]
    congr 1
    rw [ENNReal.ofReal, toNNReal_of_nonneg pi_nonneg]
    rfl
  let f : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ := LinearMap.prodMap (w • LinearMap.id) LinearMap.id
  have det : LinearMap.det f = w := by
    rw [LinearMap.det_prodMap]
    simp
  have pre : {z : ℝ × ℝ | (w * z.1) ^ 2 + z.2 ^ 2 ≤ (w * A) ^ 2} =
      f ⁻¹' {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 ≤ (w * A) ^ 2} := rfl
  rw [pre, Measure.addHaar_preimage_linearMap volume (by rw [det]; exact hw.ne'), det, disc,
    abs_of_pos (inv_pos.mpr hw), ← ENNReal.ofReal_mul (inv_pos.mpr hw).le]
  congr 1
  field_simp

end Arche.Lessons.Mechanics.Oscillators
