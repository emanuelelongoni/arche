import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace Arche.Developments.TenTimes.Claim7

open Module.End

/-!
Certificate for the claim `m7` of `dev.lin.invariant.lines.ten-times`, stated in the problem
"Operators that respect each other".
-/

/-- Let `S T = T S` for operators on a vector space over a field, of any dimension, and `T v = c v`.
Then `T(Sv) = c Sv`. If moreover `v` is not `0` and all solutions `u` of `T u = c u` are multiples
of `v`, then `S v` is a multiple of `v`.

If a real 2 by 2 matrix does not change when its two rows are exchanged and then its two columns, it
is `(a b; b a)` for some `a` and `b`; and each matrix `(a b; b a)` has the eigenvectors `(1, 1)` for
`a + b` and `(1, -1)` for `a - b`. -/
theorem certificate :
    (∀ (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (S T : Module.End K V) (c : K) (v : V),
      S * T = T * S → T v = c • v →
        T (S v) = c • S v ∧
        (v ≠ 0 → (∀ u, T u = c • u → ∃ r : K, u = r • v) → ∃ r : K, S v = r • v)) ∧
    (∀ A : Matrix (Fin 2) (Fin 2) ℝ,
      (A.submatrix (Equiv.swap 0 1) id).submatrix id (Equiv.swap 0 1) = A →
        ∃ a b : ℝ, A = !![a, b; b, a]) ∧
    ∀ a b : ℝ,
      HasEigenvector (Matrix.toLin' !![a, b; b, a]) (a + b) ![1, 1] ∧
      HasEigenvector (Matrix.toLin' !![a, b; b, a]) (a - b) ![1, -1] := by
  refine ⟨fun K V _ _ _ S T c v hST hv => ?_, fun A hA => ⟨A 0 0, A 0 1, ?_⟩, fun a b => ⟨?_, ?_⟩⟩
  · have h : T (S v) = c • S v := by
      rw [← mul_apply_eq_comp, ← hST, mul_apply_eq_comp, hv, map_smul]
    exact ⟨h, fun _ hu => hu _ h⟩
  · have h1 : A 0 1 = A 1 0 := by simpa using congrFun (congrFun hA 1) 0
    have h2 : A 0 0 = A 1 1 := by simpa using congrFun (congrFun hA 1) 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h1, h2]
  · refine hasEigenvector_iff.2 ⟨mem_eigenspace_iff.2 ?_, fun h => by simpa using congrFun h 0⟩
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  · refine hasEigenvector_iff.2 ⟨mem_eigenspace_iff.2 ?_, fun h => by simpa using congrFun h 0⟩
    ext i
    fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring

end Arche.Developments.TenTimes.Claim7
