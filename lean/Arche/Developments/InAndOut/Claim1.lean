import Mathlib.LinearAlgebra.Trace
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.InAndOut.Claim1

/-!
Certificate for the claim `m1` of `dev.lin.tensors.maps.in-and-out`, stated in the opening and
where the guess is recalled. A matrix `A` acts on columns by `Matrix.mulVecLin A`, that is
`v ↦ A v`.
-/

/-- The first matrix of the opening. -/
noncomputable def first : Matrix (Fin 2) (Fin 2) ℝ := (1 / 10 : ℝ) • !![1, 3; 3, 9]

/-- The second matrix of the opening. -/
noncomputable def second : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 3 : ℝ) • !![2, -1, -1; -1, 2, -1; -1, -1, 2]

/-- An operator with `P ^ 2 = P` on a real space of finite dimension has the dimension of its image
as its trace. -/
theorem trace_eq_of_idempotent {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (P : V →ₗ[ℝ] V) (h : ∀ v, P (P v) = P v) :
    LinearMap.trace ℝ V P = Module.finrank ℝ (LinearMap.range P) := by
  refine LinearMap.IsProj.trace (p := LinearMap.range P) ⟨fun v => ⟨v, rfl⟩, ?_⟩
  rintro _ ⟨v, rfl⟩
  exact h v

/-- The claim `m1`. -/
theorem certificate :
    -- both matrices satisfy `P ^ 2 = P`
    first ^ 2 = first ∧ second ^ 2 = second ∧
    -- the image of the first is the line of `(1, 3)`
    LinearMap.range (Matrix.mulVecLin first) = Submodule.span ℝ {![1, 3]} ∧
    -- the image of the second is the plane `x + y + z = 0`
    (∀ v : Fin 3 → ℝ, v ∈ LinearMap.range (Matrix.mulVecLin second) ↔ v 0 + v 1 + v 2 = 0) ∧
    -- the sums of the two diagonals
    first 0 0 + first 1 1 = 1 ∧ second 0 0 + second 1 1 + second 2 2 = 2 ∧
    -- every real matrix with `P ^ 2 = P`: the sum of the diagonal is the dimension of the image
    (∀ (n : ℕ) (P : Matrix (Fin n) (Fin n) ℝ), P ^ 2 = P →
      ∑ i, P i i = Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin P))) := by
  refine ⟨?_, ?_, ?_, fun v => ⟨?_, fun h => ⟨v, ?_⟩⟩, ?_, ?_, fun n P h => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [first, pow_two, Matrix.mul_apply, Fin.sum_univ_two] <;>
      norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [second, pow_two, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  · ext v
    rw [Submodule.mem_span_singleton]
    constructor
    · rintro ⟨u, rfl⟩
      refine ⟨(u 0 + 3 * u 1) / 10, ?_⟩
      ext i
      fin_cases i <;> simp [first, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
    · rintro ⟨a, rfl⟩
      refine ⟨a • ![1, 3], ?_⟩
      ext i
      fin_cases i <;> simp [first, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  · rintro ⟨u, rfl⟩
    simp [second, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  · ext i
    fin_cases i <;> simp [second, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> linarith
  · simp [first]; norm_num
  · simp [second]; norm_num
  · have h' : ∀ v, Matrix.mulVecLin P (Matrix.mulVecLin P v) = Matrix.mulVecLin P v := fun v => by
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← pow_two, h]
    rw [← trace_eq_of_idempotent _ h']
    exact (Matrix.trace_mulVecLin_eq P).symm

end Arche.Developments.InAndOut.Claim1
