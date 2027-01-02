import Arche.Lessons.Linear.LUMinors

set_option autoImplicit false

namespace Arche.Developments.Factorisation.Claim2

/-!
Certificate for the claim `m2` of `dev.lin.pivot.lu.factorisation`, stated in the section
"Three factors".

`LDU A L d U` says that `L` is lower and `U` upper triangular, both with ones on the diagonal, and that
`L * D * U = A`, where `D` is the diagonal matrix with the entries `d`. `minor A k _` is the determinant
of the block in the first `k` rows and columns.
-/

open Matrix Arche.Lessons.Linear.LDU Arche.Lessons.Linear.LUMinors

/-- The claim `m2`, over every field and for every size `n`. -/
theorem certificate (K : Type*) [Field K] (n : ℕ) :
    -- in an invertible symmetric matrix `A = LDU` the factor `U` is the transpose of `L`
    (∀ (A L U : Matrix (Fin n) (Fin n) K) (d : Fin n → K), IsUnit A → LDU A L d U → Aᵀ = A →
      U = Lᵀ) ∧
    -- the zero matrix is `L * 0 * U` for all `L` and `U` of the two shapes
    (∀ L U : Matrix (Fin n) (Fin n) K, UnitLower L → UnitUpper U → LDU 0 L 0 U) ∧
    -- for `n ≥ 2` it can be written in more than one way
    (2 ≤ n → ∃ (L U L' U' : Matrix (Fin n) (Fin n) K) (d d' : Fin n → K),
      LDU 0 L d U ∧ LDU 0 L' d' U' ∧ (L, d, U) ≠ (L', d', U')) ∧
    -- all its leading principal minors are `0`
    (∀ k hk, 1 ≤ k → minor (0 : Matrix (Fin n) (Fin n) K) k hk = 0) := by
  refine ⟨fun A L U d a h s => ?_, fun L U l u => ⟨l, u, by simp⟩, fun hn => ?_, fun k hk h => ?_⟩
  · have g : LDU A Uᵀ d Lᵀ := by
      refine ⟨⟨fun i j => h.2.1.1 j i, h.2.1.2⟩, ⟨fun i j => h.1.1 j i, h.1.2⟩, ?_⟩
      rw [← s, ← h.2.2]
      simp [Matrix.mul_assoc]
    exact (ldu_unique a h g).2.2
  · obtain ⟨base, M, m, ne⟩ := zero_not_unique K hn
    exact ⟨M, 1, 1, 1, 0, 0, m, base, fun e => ne (congrArg Prod.fst e)⟩
  · have : Nonempty (Fin k) := ⟨⟨0, h⟩⟩
    exact Matrix.det_zero

end Arche.Developments.Factorisation.Claim2
