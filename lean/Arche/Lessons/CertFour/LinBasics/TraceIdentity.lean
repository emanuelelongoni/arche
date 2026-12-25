import Mathlib

namespace Arche.Lessons.CertFour.LinBasics.TraceIdentity

open Matrix

/-- grp.linear.two-by-two-trace-determinant-identity.proof-multiply-the-entries.

`A² - tA + dI = 0` with `t = a₁₁ + a₂₂` and `d = det A = a₁₁a₂₂ - a₁₂a₂₁`, over any commutative
ring. -/
theorem identity {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    A.det = A 0 0 * A 1 1 - A 0 1 * A 1 0 ∧
      A ^ 2 - (A 0 0 + A 1 1) • A + A.det • (1 : Matrix (Fin 2) (Fin 2) R) = 0 := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, A = !![a, b; c, d] :=
    ⟨_, _, _, _, eta_fin_two A⟩
  have hd : (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) R).det = a * d - b * c := det_fin_two_of a b c d
  -- the entries of the square
  have square : (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) R) ^ 2 =
      !![a ^ 2 + b * c, (a + d) * b; (a + d) * c, c * b + d ^ 2] := by
    rw [pow_two, mul_fin_two]
    congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  -- subtracting `(a + d) A` leaves a diagonal matrix
  have diag : (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) R) ^ 2 - (a + d) • !![a, b; c, d] =
      (b * c - a * d) • (1 : Matrix (Fin 2) (Fin 2) R) := by
    rw [square]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  refine ⟨by rw [hd]; rfl, ?_⟩
  change _ ^ 2 - (a + d) • _ + _ = _
  rw [diag, hd, ← add_smul]
  simp

end Arche.Lessons.CertFour.LinBasics.TraceIdentity
