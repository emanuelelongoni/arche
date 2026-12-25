import Arche.Developments.OneProof.Room
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.OneProof.Claim7

/-!
Certificate for the claim `m7` of `dev.ana.contract.banach.one-proof-many-spaces`, stated in the
section "Without an edge".

`C.toEuclideanLin p` is the point `Cp` of `ℝⁿ` with the usual length.
-/

open Matrix Filter Topology

variable {n : ℕ}

/-- The matrix `C` makes every vector shorter, at least by the factor `q`. -/
def Shortens (q : ℝ) (C : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ p : EuclideanSpace ℝ (Fin n), ‖C.toEuclideanLin p‖ ≤ q * ‖p‖

/-- One solution for each `y`, and the walk from `0` leads to it. -/
theorem solve {q : ℝ} (q1 : q < 1) {C : Matrix (Fin n) (Fin n) ℝ} (h : Shortens q C)
    (y : EuclideanSpace ℝ (Fin n)) :
    ∃ p, p - C.toEuclideanLin p = y ∧ (∀ p', p' - C.toEuclideanLin p' = y → p' = p) ∧
      Tendsto (fun k => (fun p => y + C.toEuclideanLin p)^[k] 0) atTop (𝓝 p) := by
  obtain ⟨p, fix, uniq, lim⟩ := Room.banach' q1 (fun p => y + C.toEuclideanLin p) fun p p' => by
    rw [dist_add_left, dist_eq_norm, dist_eq_norm, ← map_sub]
    exact h _
  exact ⟨p, sub_eq_iff_eq_add.2 fix.symm, fun p' hp' => uniq p' (sub_eq_iff_eq_add.1 hp').symm,
    lim 0⟩

/-- `1 - C` is invertible. -/
theorem isUnit {q : ℝ} (q1 : q < 1) {C : Matrix (Fin n) (Fin n) ℝ} (h : Shortens q C) :
    IsUnit (1 - C) := by
  rw [← mulVec_injective_iff_isUnit]
  intro v w e
  obtain ⟨p, -, uniq, -⟩ := solve q1 h (WithLp.toLp 2 ((1 - C) *ᵥ w))
  have k (u : Fin n → ℝ) (hu : (1 - C) *ᵥ u = (1 - C) *ᵥ w) : WithLp.toLp 2 u = p := by
    apply uniq
    rw [← hu, sub_mulVec, one_mulVec]
    rfl
  exact WithLp.toLp_injective 2 ((k v e).trans (k w rfl).symm)

/-- The places of the walk. -/
theorem walk (C : Matrix (Fin n) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (fun p => y + C.toEuclideanLin p)^[k] 0 =
      ∑ i ∈ Finset.range k, (C ^ i).toEuclideanLin y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Finset.sum_range_succ', map_sum, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_succ', toLpLin_mul_same]
      rfl
    · simp

/-- The matrix of the exercise. -/
noncomputable def example₂ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1 / 2; 1 / 3, 0]

/-- The claim `m7`, for every `n`. -/
theorem certificate :
    (∀ (n : ℕ) (q : ℝ) (C : Matrix (Fin n) (Fin n) ℝ), q < 1 → Shortens q C →
      ∀ y : EuclideanSpace ℝ (Fin n),
        -- exactly one solution of `p - Cp = y`
        ∃ p, p - C.toEuclideanLin p = y ∧ (∀ p', p' - C.toEuclideanLin p' = y → p' = p) ∧
          -- the walk from `0` of the step `p ↦ y + Cp` is `y, y + Cy, y + Cy + C²y, …`
          (∀ k, (fun p => y + C.toEuclideanLin p)^[k + 1] 0 =
            ∑ i ∈ Finset.range (k + 1), (C ^ i).toEuclideanLin y) ∧
          -- and converges to the solution
          Tendsto (fun k => (fun p => y + C.toEuclideanLin p)^[k] 0) atTop (𝓝 p)) ∧
    -- the exercise
    (example₂ ^ 2 = (1 / 6 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧ IsUnit (1 - example₂) ∧
      (1 - example₂)⁻¹ = (6 / 5 : ℝ) • (1 + example₂)) ∧
    -- what is near an invertible matrix is invertible
    ∀ (n : ℕ) (q : ℝ) (A D : Matrix (Fin n) (Fin n) ℝ), q < 1 → IsUnit A →
      Shortens q (A⁻¹ * D) → IsUnit (A - D) := by
  refine ⟨fun n q C q1 h y => ?_, ?_, fun n q A D q1 hA h => ?_⟩
  · obtain ⟨p, a, b, c⟩ := solve q1 h y
    exact ⟨p, a, b, fun k => walk C y (k + 1), c⟩
  · have sq : example₂ ^ 2 = (1 / 6 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [pow_two]
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [example₂, Matrix.mul_apply, Fin.sum_univ_two]
    have inv : (1 - example₂) * ((6 / 5 : ℝ) • (1 + example₂)) = 1 := by
      have e : (1 - example₂) * (1 + example₂) = 1 - example₂ ^ 2 := by noncomm_ring
      rw [Matrix.mul_smul, e, sq]
      module
    exact ⟨sq, IsUnit.of_mul_eq_one _ inv, Matrix.inv_eq_right_inv inv⟩
  · have e : A - D = A * (1 - A⁻¹ * D) := by
      rw [mul_sub, mul_one, ← mul_assoc, Matrix.mul_nonsing_inv A ((isUnit_iff_isUnit_det A).1 hA),
        one_mul]
    rw [e]
    exact hA.mul (isUnit q1 h)

end Arche.Developments.OneProof.Claim7
