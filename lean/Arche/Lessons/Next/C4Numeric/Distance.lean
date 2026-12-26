import Arche.Lessons.Next.C4Numeric.Nearby
import Arche.Lessons.SingularValues.Existence

/-!
The nearest matrix that cannot be inverted (`lin.numeric.distance`). The singular value
decomposition is the one of `lin.svd.existence`, in the form `Existence.SVD`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.C4Numeric.Distance

open Matrix Module
open scoped Matrix.Norms.L2Operator
open Arche.Lessons.Next.C4Numeric.Nearby
open Arche.Lessons.SingularValues.Existence (SVD spectral)

variable {𝕜 : Type*} [RCLike 𝕜] {k : ℕ}

/-- Singular value decompositions `A vᵢ = σᵢ uᵢ`, `σ₁ ≥ ⋯ ≥ σₙ ≥ 0`, of a matrix with
`n = k + 1` rows and columns. -/
abbrev Dec (A : Matrix (Fin (k + 1)) (Fin (k + 1)) 𝕜) :=
  SVD (toEuclideanLin A) (k + 1) (k + 1)

variable {A : Matrix (Fin (k + 1)) (Fin (k + 1)) 𝕜}

lemma act_v (d : Dec A) (i : Fin (k + 1)) : act A (d.v i) = (d.σ i : 𝕜) • d.u i :=
  d.eqn i i rfl

/-- As `A` is invertible, all `σᵢ > 0`. -/
lemma pos (hA : IsUnit A) (d : Dec A) (i : Fin (k + 1)) : 0 < d.σ i := by
  refine lt_of_le_of_ne (d.nn i) fun h => d.v.orthonormal.ne_zero i ?_
  exact (isUnit_iff A).mp hA _ (by rw [act_v, ← h]; simp)

/-- `‖A x‖² = ∑ σᵢ² |xᵢ|²` for `x = ∑ xᵢ vᵢ`. -/
lemma length (d : Dec A) (x : EuclideanSpace 𝕜 (Fin (k + 1))) :
    ‖act A x‖ ^ 2 = ∑ i, d.σ i ^ 2 * ‖inner 𝕜 (d.v i) x‖ ^ 2 := by
  have e : act A x = ∑ i, (inner 𝕜 (d.v i) x * (d.σ i : 𝕜)) • d.u i := by
    conv_lhs => rw [← d.v.sum_repr x]
    simp only [act, map_sum, map_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [d.v.repr_apply_apply, mul_smul]
    exact congrArg _ (act_v d i)
  rw [← d.u.sum_sq_norm_inner_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [e, d.u.orthonormal.inner_right_fintype, norm_mul, RCLike.norm_ofReal, mul_pow, sq_abs,
    mul_comm]

/-- `‖A x‖ ≥ σₙ ‖x‖`. -/
lemma lower (d : Dec A) (x : EuclideanSpace 𝕜 (Fin (k + 1))) :
    d.σ (Fin.last k) * ‖x‖ ≤ ‖act A x‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [length d, mul_pow, ← d.v.sum_sq_norm_inner_right, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (d.nn _) (d.anti (Fin.le_last i)) _) (sq_nonneg _)

/-- `‖A x‖ ≤ σ₁ ‖x‖`. -/
lemma upper (d : Dec A) (x : EuclideanSpace 𝕜 (Fin (k + 1))) :
    ‖act A x‖ ≤ d.σ 0 * ‖x‖ := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (d.nn _) (norm_nonneg _))
  rw [length d, mul_pow, ← d.v.sum_sq_norm_inner_right, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (d.nn _) (d.anti (Fin.zero_le i)) _) (sq_nonneg _)

/-- Equality in the two bounds: `‖A vᵢ‖ = σᵢ`. -/
lemma attained (d : Dec A) (i : Fin (k + 1)) : ‖act A (d.v i)‖ = d.σ i := by
  rw [act_v, norm_smul, d.u.orthonormal.1, mul_one, RCLike.norm_ofReal, abs_of_nonneg (d.nn i)]

lemma norm_eq (d : Dec A) : ‖A‖ = d.σ 0 := by
  refine le_antisymm (norm_le A (d.nn 0) (upper d)) ?_
  have := act_le A (d.v 0)
  rwa [attained, d.v.orthonormal.1, mul_one] at this

/-- `‖A⁻¹‖ = 1 / σₙ`. -/
lemma norm_inv_eq (hA : IsUnit A) (d : Dec A) : ‖A⁻¹‖ = 1 / d.σ (Fin.last k) := by
  have p := pos hA d (Fin.last k)
  apply le_antisymm
  · refine norm_le _ (by positivity) fun y => ?_
    have := lower d (act A⁻¹ y)
    rw [act_inv hA] at this
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ p, mul_comm]
    exact this
  · have := act_le A⁻¹ (act A (d.v (Fin.last k)))
    rw [inv_act hA, attained, d.v.orthonormal.1] at this
    rwa [div_le_iff₀ p]

/-- Step 1. If `A + E` is not invertible, then `‖E‖ ≥ σₙ`. -/
lemma step1 (d : Dec A) {E : Matrix (Fin (k + 1)) (Fin (k + 1)) 𝕜} (h : ¬ IsUnit (A + E)) :
    d.σ (Fin.last k) ≤ ‖E‖ := by
  obtain ⟨z, hz, unit⟩ : ∃ z, act (A + E) z = 0 ∧ ‖z‖ = 1 := by
    rw [isUnit_iff] at h
    push Not at h
    obtain ⟨w, hw, w0⟩ := h
    refine ⟨((‖w‖⁻¹ : ℝ) : 𝕜) • w, by rw [act_smul, hw, smul_zero], ?_⟩
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr w0)]
  rw [act_add] at hz
  calc d.σ (Fin.last k) ≤ ‖act A z‖ := by simpa [unit] using lower d z
    _ = ‖act E z‖ := by rw [eq_neg_of_add_eq_zero_left hz, norm_neg]
    _ ≤ ‖E‖ := by simpa [unit] using act_le E z

/-- The change `E = -σₙ uₙ vₙ*` of step 2. -/
noncomputable def weakest (d : Dec A) : Matrix (Fin (k + 1)) (Fin (k + 1)) 𝕜 :=
  (-(d.σ (Fin.last k) : 𝕜)) •
    vecMulVec (d.u (Fin.last k)).ofLp (star (d.v (Fin.last k)).ofLp)

lemma act_weakest (d : Dec A) (z : EuclideanSpace 𝕜 (Fin (k + 1))) :
    act (weakest d) z =
      (-(d.σ (Fin.last k) : 𝕜) * inner 𝕜 (d.v (Fin.last k)) z) • d.u (Fin.last k) := by
  rw [weakest, act_smul_left, act_rankOne, smul_smul]

lemma norm_act_weakest (d : Dec A) (z : EuclideanSpace 𝕜 (Fin (k + 1))) :
    ‖act (weakest d) z‖ = d.σ (Fin.last k) * ‖inner 𝕜 (d.v (Fin.last k)) z‖ := by
  rw [act_weakest, norm_smul, d.u.orthonormal.1, mul_one, norm_mul, norm_neg,
    RCLike.norm_ofReal, abs_of_nonneg (d.nn _)]

/-- Step 2. For `E = -σₙ uₙ vₙ*` the matrix `A + E` is not invertible, and `‖E‖ = σₙ`. -/
lemma step2 (d : Dec A) : ¬ IsUnit (A + weakest d) ∧ ‖weakest d‖ = d.σ (Fin.last k) := by
  have vv : inner 𝕜 (d.v (Fin.last k)) (d.v (Fin.last k)) = (1 : 𝕜) := by
    rw [inner_self_eq_norm_sq_to_K, d.v.orthonormal.1]
    simp
  refine ⟨fun h => d.v.orthonormal.ne_zero (Fin.last k) ((isUnit_iff _).mp h _ ?_), ?_⟩
  · rw [act_add, act_v, act_weakest, vv, mul_one, neg_smul, add_neg_cancel]
  · apply le_antisymm
    · refine norm_le _ (d.nn _) fun z => ?_
      rw [norm_act_weakest]
      refine mul_le_mul_of_nonneg_left ?_ (d.nn _)
      simpa [d.v.orthonormal.1] using norm_inner_le_norm (𝕜 := 𝕜) (d.v (Fin.last k)) z
    · have := act_le (weakest d) (d.v (Fin.last k))
      rwa [norm_act_weakest, vv, norm_one, mul_one, d.v.orthonormal.1, mul_one] at this

/-- **`lin.numeric.distance.proof`.** An invertible matrix `A` with `n = k + 1` rows has a
singular value decomposition, and for each one, with smallest singular value `σₙ`:
`σₙ = 1 / ‖A⁻¹‖`, this is the smallest `‖E‖` with `A + E` not invertible, and the smallest
`‖E‖ / ‖A‖` is `1 / κ(A)`, where `κ(A) = ‖A‖ ‖A⁻¹‖`. Both minima are attained. -/
theorem distance (hA : IsUnit A) :
    Nonempty (Dec A) ∧ ∀ d : Dec A,
      d.σ (Fin.last k) = 1 / ‖A⁻¹‖ ∧
      IsLeast {t : ℝ | ∃ E, ¬ IsUnit (A + E) ∧ t = ‖E‖} (d.σ (Fin.last k)) ∧
      IsLeast {t : ℝ | ∃ E, ¬ IsUnit (A + E) ∧ t = ‖E‖ / ‖A‖} (1 / (‖A‖ * ‖A⁻¹‖)) := by
  constructor
  · obtain ⟨d, -⟩ := spectral (toEuclideanLin A) (n := k + 1) (m := k + 1) (by simp) (by simp)
    exact ⟨d⟩
  intro d
  have p := pos hA d (Fin.last k)
  have p1 := pos hA d 0
  -- `κ(A) = σ₁ / σₙ`
  have kappa : 1 / (‖A‖ * ‖A⁻¹‖) = d.σ (Fin.last k) / ‖A‖ := by
    rw [norm_inv_eq hA d, norm_eq d]
    field_simp
  refine ⟨by rw [norm_inv_eq hA d, one_div_one_div],
    ⟨⟨_, (step2 d).1, (step2 d).2.symm⟩, ?_⟩, ⟨⟨_, (step2 d).1, ?_⟩, ?_⟩⟩
  · rintro _ ⟨E, h, rfl⟩
    exact step1 d h
  · rw [kappa, (step2 d).2]
  · rintro _ ⟨E, h, rfl⟩
    rw [kappa]
    exact div_le_div_of_nonneg_right (step1 d h) (norm_nonneg _)

end Arche.Lessons.Next.C4Numeric.Distance
