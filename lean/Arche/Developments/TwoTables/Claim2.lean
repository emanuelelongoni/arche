import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.Field.Defs

set_option autoImplicit false

namespace Arche.Developments.TwoTables.Claim2

open Matrix

/-!
Certificate for the claim `m2` of `dev.lin.bases.matrix.two-tables`, stated in the section "Why are
matrices multiplied like that?". The function `fun i => B i j` is the `j`-th column of `B`, and
`A i` is the `i`-th row of `A`.
-/

/-- The claim `m2`, over every field `K` and for matrices of all sizes that fit. -/
theorem certificate (K : Type*) [Field K] :
    -- the `j`-th column of `AB` is `A` times the `j`-th column of `B`
    (∀ (m n p : ℕ) (A : Matrix (Fin m) (Fin n) K) (B : Matrix (Fin n) (Fin p) K) (j : Fin p),
      (fun i => (A * B) i j) = A *ᵥ (fun k => B k j)) ∧
    -- the `i`-th row of `AB` is the combination of the rows of `B` with the entries of the
    -- `i`-th row of `A`
    (∀ (m n p : ℕ) (A : Matrix (Fin m) (Fin n) K) (B : Matrix (Fin n) (Fin p) K) (i : Fin m),
      (A * B) i = ∑ k, A i k • B k) ∧
    -- two matrices for which the order matters
    (∃ A B : Matrix (Fin 2) (Fin 2) K, A * B ≠ B * A) := by
  refine ⟨fun m n p A B j => rfl, fun m n p A B i => ?_, !![0, 1; 0, 0], !![0, 0; 1, 0], ?_⟩
  · ext j
    simp [Matrix.mul_apply, Finset.sum_apply]
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h00

end Arche.Developments.TwoTables.Claim2
