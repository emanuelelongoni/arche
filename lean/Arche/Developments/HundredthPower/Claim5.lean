import Arche.Lessons.CharPoly.Nilpotent

set_option autoImplicit false

namespace Arche.Developments.HundredthPower.Claim5

/-!
Certificate for the claim `m5` of `dev.lin.annihilate.nilpotent.hundredth-power`, stated in the
problem "A commutator that commutes".
-/

/-- Let `A` and `B` be `n` by `n` matrices over a field of characteristic 0, and `C = AB - BA`. If
`C` commutes with `A`, then `C` is nilpotent. -/
theorem certificate {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (A B C : Matrix (Fin n) (Fin n) K) (hC : C = A * B - B * A) (hA : C * A = A * C) :
    IsNilpotent C := by
  rw [Arche.Lessons.CharPoly.Nilpotent.traces]
  intro i hi _
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  have hk : C ^ k * A = A * C ^ k := (Commute.pow_left hA k).eq
  have h : C ^ (k + 1) = A * (C ^ k * B) - C ^ k * B * A := by
    rw [pow_succ]
    nth_rewrite 2 [hC]
    rw [mul_sub, ← mul_assoc, ← mul_assoc, hk, mul_assoc A]
  rw [h, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

end Arche.Developments.HundredthPower.Claim5
