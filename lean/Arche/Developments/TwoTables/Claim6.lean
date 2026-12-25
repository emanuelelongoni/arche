import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

set_option autoImplicit false

namespace Arche.Developments.TwoTables.Claim6

open Matrix Real

/-!
Certificate for the claim `m6` of `dev.lin.bases.matrix.two-tables`, stated in the problem "Two
mirrors".

The plane is `EuclideanSpace ℝ (Fin 2)`, the pairs of real numbers with the usual inner product,
`!₂[x, y]` is the pair `(x, y)`, and `v.ofLp` is the pair `v` as a column.
-/

/-- The matrix of the turn by the angle `a`. -/
noncomputable def R (a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![cos a, -sin a; sin a, cos a]

/-- The matrix of the reflection in the line in the direction of `(1, 0)`. -/
def D : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

/-- The matrix of the claim. -/
noncomputable def S (a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![cos (2 * a), sin (2 * a); sin (2 * a), -cos (2 * a)]

/-- The line through 0 that makes the angle `a` with the direction of `(1, 0)`. -/
noncomputable def line (a : ℝ) : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
  Submodule.span ℝ {!₂[cos a, sin a]}

noncomputable instance (a : ℝ) : (line a).HasOrthogonalProjection := by
  unfold line; infer_instance

/-- `S a` is the matrix of the orthogonal reflection in the line with the angle `a`. -/
theorem reflection_line (a : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    ((line a).reflection v).ofLp = S a *ᵥ v.ofLp := by
  have h : ‖(!₂[cos a, sin a] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [Fin.sum_univ_two]
  have e : (line a).reflection v = (Submodule.span ℝ {!₂[cos a, sin a]}).reflection v := rfl
  have hs := sin_sq_add_cos_sq a
  rw [e, Submodule.reflection_singleton_apply]
  ext i
  fin_cases i
  · simp [h, S, PiLp.inner_apply, Fin.sum_univ_two, Matrix.mulVec, dotProduct, cos_two_mul,
      sin_two_mul]
    ring
  · simp [h, S, PiLp.inner_apply, Fin.sum_univ_two, Matrix.mulVec, dotProduct, cos_two_mul,
      sin_two_mul]
    linear_combination 2 * v.ofLp 1 * hs

/-- Two reflections are a turn by twice the angle between the lines. -/
theorem S_mul_S (a b : ℝ) : S a * S b = R (2 * (a - b)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [S, R, Matrix.mul_apply, Fin.sum_univ_two, mul_sub, cos_sub, sin_sub] <;> ring

/-- The lines are equal exactly when the sine of the difference of the angles is 0. -/
theorem line_eq_iff (a b : ℝ) : line a = line b ↔ sin (a - b) = 0 := by
  have key : ∀ a b : ℝ, sin (a - b) = 0 → line a ≤ line b := by
    intro a b h
    rw [line, Submodule.span_singleton_le_iff_mem, line, Submodule.mem_span_singleton]
    refine ⟨cos (a - b), ?_⟩
    have h1 : cos a = cos (a - b) * cos b := by
      have := cos_add (a - b) b
      rw [sub_add_cancel, h] at this
      linarith
    have h2 : sin a = cos (a - b) * sin b := by
      have := sin_add (a - b) b
      rw [sub_add_cancel, h] at this
      linarith
    ext i
    fin_cases i
    · simpa using h1.symm
    · simpa using h2.symm
  constructor
  · intro h
    have hm : (!₂[cos a, sin a] : EuclideanSpace ℝ (Fin 2)) ∈ line b := by
      rw [← h]; exact Submodule.mem_span_singleton_self _
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hm
    have h0 : c * cos b = cos a := by simpa using congrArg (fun v => v.ofLp 0) hc
    have h1 : c * sin b = sin a := by simpa using congrArg (fun v => v.ofLp 1) hc
    rw [sin_sub, ← h0, ← h1]
    ring
  · intro h
    refine le_antisymm (key a b h) (key b a ?_)
    rw [← neg_sub, sin_neg, h, neg_zero]

/-- The lines are perpendicular exactly when the cosine of the difference of the angles is 0. -/
theorem line_isOrtho_iff (a b : ℝ) : line a ⟂ line b ↔ cos (a - b) = 0 := by
  rw [line, line, Submodule.isOrtho_span]
  simp only [Set.mem_singleton_iff, forall_eq]
  rw [cos_sub]
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

/-- The claim `m6`. -/
theorem certificate (a b : ℝ) :
    -- `S a` is the matrix of the orthogonal reflection in the line spanned by `(cos a, sin a)`
    (∀ v : EuclideanSpace ℝ (Fin 2),
      ((Submodule.span ℝ {(!₂[cos a, sin a] : EuclideanSpace ℝ (Fin 2))}).reflection v).ofLp =
        S a *ᵥ v.ofLp) ∧
    -- turn, reflect in the direction of `(1, 0)`, and turn back
    S a = R a * D * R (-a) ∧
    S a = R (2 * a) * D ∧
    -- two reflections are a turn
    S a * S b = R (2 * (a - b)) ∧
    -- the order does not matter exactly when the lines are equal or perpendicular
    (S a * S b = S b * S a ↔ line a = line b ∨ line a ⟂ line b) := by
  refine ⟨reflection_line a, ?_, ?_, S_mul_S a b, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [S, R, D, Matrix.mul_apply, Fin.sum_univ_two, cos_two_mul', sin_two_mul] <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [S, R, D, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [line_eq_iff, line_isOrtho_iff, S_mul_S, S_mul_S, ← mul_eq_zero]
    have hneg : 2 * (b - a) = -(2 * (a - b)) := by ring
    have h2 := sin_two_mul (a - b)
    rw [hneg]
    constructor
    · intro h
      have h10 := congrFun (congrFun h 1) 0
      simp [R] at h10
      linarith
    · intro h
      have h0 : sin (2 * (a - b)) = 0 := by rw [h2]; linarith
      simp only [R, cos_neg, sin_neg, h0, neg_zero]

end Arche.Developments.TwoTables.Claim6
