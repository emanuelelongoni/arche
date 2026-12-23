import Arche.Lessons.Mechanics.Determinant
import Arche.Lessons.Mechanics.FlowDerivative
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic

/-!
Liouville's theorem: the flow of Hamilton's equations preserves the area form, and so it preserves
the volume. The phase space is `ℝ²ⁿ` with the coordinates `(q, p)` of `Shared.lean` and the
Lebesgue measure.
-/

open Matrix hiding J J_transpose
open Set Filter Topology MeasureTheory

namespace Arche.Lessons.Mechanics.Flow

open Shared FlowMap LinearEquation FlowDerivative

variable {n : ℕ}

/-- The gradient `(H_q, H_p)`. -/
noncomputable def grad (H : (Ix n → ℝ) → ℝ) (x : Ix n → ℝ) : Ix n → ℝ :=
  fun i => fderiv ℝ H x (Pi.single i 1)

/-- The right side of Hamilton's equations, `x' = J∇H(x)`. -/
noncomputable def field (H : (Ix n → ℝ) → ℝ) (x : Ix n → ℝ) : Ix n → ℝ := J n ℝ *ᵥ grad H x

/-- The equations are `q' = H_p`, `p' = -H_q`. -/
lemma field_eq (H : (Ix n → ℝ) → ℝ) (x : Ix n → ℝ) (j : Fin n) :
    field H x (.inl j) = fderiv ℝ H x (Pi.single (.inr j) 1) ∧
      field H x (.inr j) = -fderiv ℝ H x (Pi.single (.inl j) 1) := by
  constructor <;> simp [field, grad, J, fromBlocks_mulVec, neg_mulVec]

/-- The matrix of the second derivatives of `H`. -/
noncomputable def hess (H : (Ix n → ℝ) → ℝ) (x : Ix n → ℝ) : Matrix (Ix n) (Ix n) ℝ :=
  fun i j => fderiv ℝ (fderiv ℝ H) x (Pi.single j 1) (Pi.single i 1)

variable {H : (Ix n → ℝ) → ℝ} {U : Set (Ix n → ℝ)} {x : Ix n → ℝ} {t T : ℝ}

lemma hess_symm (hU : IsOpen U) (hH : ContDiffOn ℝ 2 H U) (hx : x ∈ U) :
    (hess H x)ᵀ = hess H x := by
  have h := (hH.contDiffAt (hU.mem_nhds hx)).isSymmSndFDerivAt (by simp)
  ext i j
  exact h.eq _ _

lemma grad_contDiffOn (hU : IsOpen U) (hH : ContDiffOn ℝ 2 H U) : ContDiffOn ℝ 1 (grad H) U := by
  rw [contDiffOn_pi]
  intro i
  exact (hH.fderiv_of_isOpen hU (by norm_num)).clm_apply contDiffOn_const

lemma field_contDiffOn (hU : IsOpen U) (hH : ContDiffOn ℝ 2 H U) : ContDiffOn ℝ 1 (field H) U :=
  (LinearMap.toContinuousLinearMap (J n ℝ).mulVecLin).contDiff.comp_contDiffOn
    (grad_contDiffOn hU hH)

/-- The derivative of `J∇H` is `JS`, where `S` is the matrix of the second derivatives. -/
lemma fderiv_field (hU : IsOpen U) (hH : ContDiffOn ℝ 2 H U) (hx : x ∈ U) (v : Ix n → ℝ) :
    fderiv ℝ (field H) x v = J n ℝ *ᵥ (hess H x *ᵥ v) := by
  have d1 : DifferentiableAt ℝ (fderiv ℝ H) x :=
    ((hH.fderiv_of_isOpen hU (m := 1) (by norm_num)).differentiableOn one_ne_zero).differentiableAt
      (hU.mem_nhds hx)
  have dg : HasFDerivAt (grad H) (LinearMap.toContinuousLinearMap (hess H x).mulVecLin) x := by
    rw [hasFDerivAt_pi']
    intro i
    have h := d1.hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single i 1 : Ix n → ℝ) x)
    refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    have e : v = ∑ j, v j • (Pi.single j 1 : Ix n → ℝ) := by
      simpa using (pi_eq_sum_univ' v)
    conv_lhs => rw [e]
    simp [hess, mulVec, dotProduct, mul_comm, -Fintype.sum_sum_type]
  have df : HasFDerivAt (field H) ((LinearMap.toContinuousLinearMap (J n ℝ).mulVecLin).comp
      (LinearMap.toContinuousLinearMap (hess H x).mulVecLin)) x :=
    (LinearMap.toContinuousLinearMap (J n ℝ).mulVecLin).hasFDerivAt.comp x dg
  rw [df.fderiv]
  rfl

/-- The computation `MᵀSJᵀJM + MᵀJJSM = MᵀSM - MᵀSM = 0`. -/
lemma cancel {S : Matrix (Ix n) (Ix n) ℝ} (hS : Sᵀ = S) (u v : Ix n → ℝ) :
    omega (J n ℝ *ᵥ (S *ᵥ u)) v + omega u (J n ℝ *ᵥ (S *ᵥ v)) = 0 := by
  have move : ∀ (A : Matrix (Ix n) (Ix n) ℝ) (a b : Ix n → ℝ),
      (A *ᵥ a) ⬝ᵥ b = a ⬝ᵥ (Aᵀ *ᵥ b) := fun A a b => by
    rw [← vecMul_transpose, dotProduct_mulVec]
  have h1 : omega (J n ℝ *ᵥ (S *ᵥ u)) v = u ⬝ᵥ (S *ᵥ v) := by
    rw [omega, move, mulVec_mulVec, J_transpose, neg_mul, J_mul_J, neg_neg, one_mulVec, move, hS]
  have h2 : omega u (J n ℝ *ᵥ (S *ᵥ v)) = -(u ⬝ᵥ (S *ᵥ v)) := by
    rw [omega, mulVec_mulVec, J_mul_J, neg_mulVec, one_mulVec, dotProduct_neg]
  rw [h1, h2, add_neg_cancel]

/-- The derivative of `ω(u(t), v(t))`. -/
lemma omega_deriv {u v : ℝ → Ix n → ℝ} {u' v' : Ix n → ℝ} {I : Set ℝ}
    (hu : HasDerivWithinAt u u' I t) (hv : HasDerivWithinAt v v' I t) :
    HasDerivWithinAt (fun s => omega (u s) (v s)) (omega u' (v t) + omega (u t) v') I t := by
  have du := hasDerivWithinAt_pi.mp hu
  have dv := hasDerivWithinAt_pi.mp hv
  simp only [omega_eq]
  rw [← Finset.sum_add_distrib]
  refine HasDerivWithinAt.fun_sum fun j _ => ?_
  refine (((du (.inl j)).mul (dv (.inr j))).sub ((du (.inr j)).mul (dv (.inl j)))).congr_deriv ?_
  ring

/-- The matrix of the derivative `Dφ_t(x)`. -/
noncomputable def jac (H : (Ix n → ℝ) → ℝ) (U : Set (Ix n → ℝ)) (t : ℝ) (x : Ix n → ℝ) :
    Matrix (Ix n) (Ix n) ℝ :=
  LinearMap.toMatrix' (fderiv ℝ (flow (field H) U t) x : (Ix n → ℝ) →ₗ[ℝ] (Ix n → ℝ))

lemma jac_mulVec (v : Ix n → ℝ) : jac H U t x *ᵥ v = fderiv ℝ (flow (field H) U t) x v := by
  rw [jac, LinearMap.toMatrix'_mulVec]
  rfl

/-- Step 1 for times `T ≥ 0`: `ω(M(t)u, M(t)v)` has the derivative zero, so it keeps the value
at the time `0`. -/
lemma symplectic_forward (hU : IsOpen U) (hH : ContDiffOn ℝ 2 H U) (hT : 0 ≤ T)
    (h : Reaches (field H) U T x) :
    DifferentiableAt ℝ (flow (field H) U T) x ∧ Symplectic (jac H U T x) := by
  have hf := field_contDiffOn hU hH
  obtain ⟨W, oW, xW, -, smooth, lin⟩ := flowDerivative hU hf hT h
  have hTT : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  refine ⟨((smooth T hTT).differentiableOn one_ne_zero).differentiableAt (oW.mem_nhds xW),
    fun u v => ?_⟩
  obtain ⟨start, eq⟩ := (lin x xW).1
  have inU : ∀ t ∈ Icc 0 T, flow (field H) U t x ∈ U := fun t ht =>
    ((flow_solves hU hf h).2 t (by rwa [uIcc_of_le hT])).2.1
  have d : ∀ w : Ix n → ℝ, ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (fun s => fderiv ℝ (flow (field H) U s) x w)
        (J n ℝ *ᵥ (hess H (flow (field H) U t x) *ᵥ fderiv ℝ (flow (field H) U t) x w))
        (Icc 0 T) t := by
    intro w t ht
    have := (eq t ht).clm_apply (hasDerivWithinAt_const t (Icc 0 T) w)
    refine this.congr_deriv ?_
    rw [← fderiv_field hU hH (inU t ht)]
    simp
  have zero : ∀ t ∈ Icc 0 T, HasDerivWithinAt
      (fun s => omega (fderiv ℝ (flow (field H) U s) x u) (fderiv ℝ (flow (field H) U s) x v))
      0 (Icc 0 T) t := fun t ht =>
    (omega_deriv (d u t ht) (d v t ht)).congr_deriv (cancel (hess_symm hU hH (inU t ht)) _ _)
  have const := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) zero
    (by simp) ⟨le_rfl, hT⟩ hTT
  rw [zero_mul] at const
  have e := sub_eq_zero.mp (norm_le_zero_iff.mp const)
  rw [jac_mulVec, jac_mulVec, e]
  dsimp only at start
  rw [start]
  rfl

lemma field_neg : -field H = field (fun x => -H x) := by
  funext x
  have : grad (fun x => -H x) x = -grad H x := by
    funext i
    simp [grad]
  rw [Pi.neg_apply, field, field, this, mulVec_neg]

/-- Step 1 for all times. For negative times reverse the time, which replaces `H` by `-H`. -/
lemma symplectic (hU : IsOpen U) (hH : ContDiffOn ℝ 2 H U) (h : Reaches (field H) U t x) :
    DifferentiableAt ℝ (flow (field H) U t) x ∧ Symplectic (jac H U t x) := by
  rcases le_total 0 t with ht | ht
  · exact symplectic_forward hU hH ht h
  · have hf := field_contDiffOn hU hH
    have ht' : 0 ≤ -t := neg_nonneg.mpr ht
    have h' := reaches_neg h
    obtain ⟨W, oW, xW, near, -⟩ := flowDerivative (f := -field H) hU hf.neg ht' h'
    have same : flow (field H) U t =ᶠ[𝓝 x] flow (field fun x => -H x) U (-t) := by
      filter_upwards [oW.mem_nhds xW] with z hz
      have r := reaches_neg (near z hz (-t) ⟨ht', le_rfl⟩)
      rw [neg_neg, neg_neg] at r
      rw [← field_neg, flow_neg hU hf r]
    rw [field_neg] at h'
    obtain ⟨d, s⟩ := symplectic_forward hU hH.neg ht' h'
    refine ⟨same.differentiableAt_iff.mpr d, ?_⟩
    rw [jac, same.fderiv_eq]
    exact s

/-- geo.mechanics.flow.proof (Liouville's theorem). Wherever `φ_t` exists, its derivative is a
symplectic matrix. If `φ_t` exists on a Borel set `B`, then `φ_t(B)` has the same volume as `B`. -/
theorem liouville (hU : IsOpen U) (hH : ContDiffOn ℝ 2 H U) :
    (∀ t x, Reaches (field H) U t x →
      DifferentiableAt ℝ (flow (field H) U t) x ∧ Symplectic (jac H U t x)) ∧
    ∀ t (B : Set (Ix n → ℝ)), MeasurableSet B → (∀ x ∈ B, Reaches (field H) U t x) →
      volume (flow (field H) U t '' B) = volume B := by
  refine ⟨fun t x h => symplectic hU hH h, fun t B hB h => ?_⟩
  have hf := field_contDiffOn hU hH
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume hB
    (fun x hx => (symplectic hU hH (h x hx)).1.hasFDerivAt.hasFDerivWithinAt)
    (fun x hx x' hx' e => flow_injective hU hf (h x hx) (h x' hx') e)]
  have one : ∀ x ∈ B, ENNReal.ofReal |(fderiv ℝ (flow (field H) U t) x).det| = 1 := by
    intro x hx
    have := Determinant.symplecticDeterminant (symplectic hU hH (h x hx)).2
    rw [jac, LinearMap.det_toMatrix'] at this
    rw [ContinuousLinearMap.det, this, abs_one, ENNReal.ofReal_one]
  rw [setLIntegral_congr_fun hB one, setLIntegral_one]

end Arche.Lessons.Mechanics.Flow
