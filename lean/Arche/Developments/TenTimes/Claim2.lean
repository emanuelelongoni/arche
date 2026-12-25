import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Arche.Developments.TenTimes.Claim2

open Module.End

/-!
Certificate for the claim `m2` of `dev.lin.invariant.lines.ten-times`, stated in the section "First
the numbers". The matrix acts on the columns `Fin 2 → ℝ`.
-/

/-- The operator of the matrix `(4 1; 2 3)` on the real plane. -/
noncomputable def T : Module.End ℝ (Fin 2 → ℝ) := Matrix.toLin' !![4, 1; 2, 3]

/-- The two equations of `T v = c v`. -/
theorem apply_eq_iff (c : ℝ) (v : Fin 2 → ℝ) :
    T v = c • v ↔ 4 * v 0 + v 1 = c * v 0 ∧ 2 * v 0 + 3 * v 1 = c * v 1 := by
  simp [T, funext_iff, dotProduct, Fin.sum_univ_two]

/-- The eigenvectors for `5` are the multiples of `(1, 1)` other than `0`. -/
theorem five (v : Fin 2 → ℝ) : HasEigenvector T 5 v ↔ v ≠ 0 ∧ ∃ a : ℝ, v = a • ![1, 1] := by
  rw [hasEigenvector_iff, mem_eigenspace_iff, apply_eq_iff, and_comm]
  refine and_congr_right fun _ => ⟨fun h => ⟨v 0, ?_⟩, ?_⟩
  · ext i
    fin_cases i
    · simp
    · simp
      linear_combination h.1
  · rintro ⟨a, rfl⟩
    constructor <;> simp <;> ring

/-- The eigenvectors for `2` are the multiples of `(1, -2)` other than `0`. -/
theorem two (v : Fin 2 → ℝ) : HasEigenvector T 2 v ↔ v ≠ 0 ∧ ∃ a : ℝ, v = a • ![1, -2] := by
  rw [hasEigenvector_iff, mem_eigenspace_iff, apply_eq_iff, and_comm]
  refine and_congr_right fun _ => ⟨fun h => ⟨v 0, ?_⟩, ?_⟩
  · ext i
    fin_cases i
    · simp
    · simp
      linear_combination h.1
  · rintro ⟨a, rfl⟩
    constructor <;> simp <;> ring

/-- The matrix `(4 1; 2 3)` has exactly the eigenvalues `5` and `2`. The eigenvectors for `5` are
the multiples of `(1, 1)` other than `0`, and those for `2` the multiples of `(1, -2)` other
than `0`. -/
theorem certificate :
    (∀ c : ℝ, HasEigenvalue (Matrix.toLin' !![4, 1; 2, 3]) c ↔ c = 5 ∨ c = 2) ∧
    (∀ v : Fin 2 → ℝ, HasEigenvector (Matrix.toLin' !![4, 1; 2, 3]) (5 : ℝ) v ↔
      v ≠ 0 ∧ ∃ a : ℝ, v = a • ![1, 1]) ∧
    (∀ v : Fin 2 → ℝ, HasEigenvector (Matrix.toLin' !![4, 1; 2, 3]) (2 : ℝ) v ↔
      v ≠ 0 ∧ ∃ a : ℝ, v = a • ![1, -2]) := by
  refine ⟨fun c => ⟨fun h => ?_, ?_⟩, five, two⟩
  · obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    obtain ⟨h1, h2⟩ := (apply_eq_iff c v).1 hv.apply_eq_smul
    have h0 : v 0 ≠ 0 := by
      intro h0
      refine hv.2 ?_
      ext i
      fin_cases i
      · simpa using h0
      · simp only [h0] at h1
        simpa using h1
    have h3 : (c - 5) * (c - 2) = 0 := by
      refine (mul_eq_zero.1 (?_ : v 0 * ((c - 5) * (c - 2)) = 0)).resolve_left h0
      linear_combination (3 - c) * h1 - h2
    rcases mul_eq_zero.1 h3 with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl)
    · exact hasEigenvalue_of_hasEigenvector
        ((five ![1, 1]).2 ⟨fun h => by simpa using congrFun h 0, 1, by simp⟩)
    · exact hasEigenvalue_of_hasEigenvector
        ((two ![1, -2]).2 ⟨fun h => by simpa using congrFun h 0, 1, by simp⟩)

end Arche.Developments.TenTimes.Claim2
