import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Trace

set_option autoImplicit false

namespace Arche.Developments.TestsForAnEquation.Claim5

/-!
Certificate for the claim `m5` of `dev.lin.spectral.adjoint.tests-for-an-equation`, stated in the
problem "Which matrices are commutators with a given one?".
-/

open Matrix

variable {n : ℕ}

/-- The inner product `tr (X Yᵀ)` of two real matrices. -/
def ip (X Y : Matrix (Fin n) (Fin n) ℝ) : ℝ := trace (X * Yᵀ)

/-- The operator `X ↦ A X - X A`. -/
def T (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.mulLeft ℝ A - LinearMap.mulRight ℝ A

theorem T_apply (A X : Matrix (Fin n) (Fin n) ℝ) : T A X = A * X - X * A := rfl

/-- Moving `A` inside the trace. -/
theorem trace_move (A X Z : Matrix (Fin n) (Fin n) ℝ) :
    trace ((A * X - X * A) * Z) = trace (X * (Z * A - A * Z)) := by
  rw [sub_mul, mul_sub, trace_sub, trace_sub, mul_assoc A X Z, trace_mul_comm A, mul_assoc X Z A,
    mul_assoc X A Z]

/-- A matrix whose product with every matrix has the trace `0` is `0`. -/
theorem eq_zero_of_trace {M : Matrix (Fin n) (Fin n) ℝ} (h : ∀ X, trace (X * M) = 0) : M = 0 := by
  ext i j
  simpa [trace_single_mul] using h (single j i 1)

/-- `Y ↦ Aᵀ Y - Y Aᵀ` is the adjoint of `T`. -/
theorem ip_T (A X Y : Matrix (Fin n) (Fin n) ℝ) :
    ip (A * X - X * A) Y = ip X (Aᵀ * Y - Y * Aᵀ) := by
  rw [ip, ip, trace_move, transpose_sub, transpose_mul, transpose_mul, transpose_transpose]

/-- The tests are enough. -/
theorem solvable_iff (A B : Matrix (Fin n) (Fin n) ℝ) :
    (∃ X, B = A * X - X * A) ↔ ∀ Z, A * Z = Z * A → trace (B * Z) = 0 := by
  constructor
  · rintro ⟨X, rfl⟩ Z hZ
    rw [trace_move, hZ, sub_self, mul_zero, trace_zero]
  · intro H
    by_contra hb
    have hb' : B ∉ LinearMap.range (T A) := fun ⟨X, hX⟩ => hb ⟨X, hX.symm⟩
    obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_notMem hb'
    -- every linear functional is `X ↦ tr (X Z)` for some `Z`
    let Z : Matrix (Fin n) (Fin n) ℝ := of fun j i => f (single i j 1)
    have hrep : ∀ X, f X = trace (X * Z) := by
      intro X
      conv_lhs => rw [matrix_eq_sum_single X]
      simp only [map_sum, trace, diag_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have h1 : single i j (X i j) = X i j • single i j (1 : ℝ) := by
        rw [smul_single, smul_eq_mul, mul_one]
      rw [h1, map_smul, smul_eq_mul]
      rfl
    refine hf ((hrep B).trans (H Z ?_))
    have h0 : Z * A - A * Z = 0 := eq_zero_of_trace fun X => by
      rw [← trace_move, ← hrep]
      exact hle ⟨X, rfl⟩
    exact (sub_eq_zero.1 h0).symm

/-- The claim `m5`. -/
theorem certificate (n : ℕ) :
    -- exactly one map satisfies the equation of the adjoint, namely `Y ↦ Aᵀ Y - Y Aᵀ`
    (∀ (A : Matrix (Fin n) (Fin n) ℝ) (S : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ),
      (∀ X Y, trace ((A * X - X * A) * Yᵀ) = trace (X * (S Y)ᵀ)) ↔
        ∀ Y, S Y = Aᵀ * Y - Y * Aᵀ) ∧
    -- the tests for `B = A X - X A` are the matrices that commute with `A`
    (∀ A B : Matrix (Fin n) (Fin n) ℝ,
      (∃ X, B = A * X - X * A) ↔ ∀ Z, A * Z = Z * A → trace (B * Z) = 0) ∧
    -- a diagonal matrix with different entries
    (∀ a : Fin n → ℝ, Function.Injective a → ∀ B : Matrix (Fin n) (Fin n) ℝ,
      (∃ X, B = diagonal a * X - X * diagonal a) ↔ ∀ i, B i i = 0) ∧
    -- the identity matrix is never of this form
    (1 ≤ n → ∀ A X : Matrix (Fin n) (Fin n) ℝ, (1 : Matrix (Fin n) (Fin n) ℝ) ≠ A * X - X * A) := by
  refine ⟨fun A S => ⟨fun h Y => ?_, fun h X Y => ?_⟩, solvable_iff, fun a ha B => ⟨?_, ?_⟩, ?_⟩
  · have h0 : (S Y)ᵀ - (Aᵀ * Y - Y * Aᵀ)ᵀ = 0 := eq_zero_of_trace fun X => by
      rw [mul_sub, trace_sub, ← h X Y, sub_eq_zero]
      exact ip_T A X Y
    exact transpose_injective (sub_eq_zero.1 h0)
  · rw [h Y]
    exact ip_T A X Y
  · rintro ⟨X, rfl⟩ i
    simp [mul_comm]
  · intro hB
    refine ⟨of fun i j => B i j / (a i - a j), ?_⟩
    ext i j
    rw [Matrix.sub_apply, diagonal_mul, mul_diagonal, of_apply]
    rcases eq_or_ne i j with rfl | hij
    · simp [hB]
    · have h1 : a i - a j ≠ 0 := sub_ne_zero.2 (ha.ne hij)
      field_simp
  · intro hn A X h
    have h1 := congrArg trace h
    rw [trace_sub, trace_mul_comm A X, sub_self, trace_one, Fintype.card_fin] at h1
    have h2 : n = 0 := by exact_mod_cast h1
    omega

end Arche.Developments.TestsForAnEquation.Claim5
