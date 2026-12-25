import Arche.Lessons.First.W7Symmetry.FalseTensor

set_option autoImplicit false

namespace Arche.Developments.OneCoordinateEach.Claim1

/-!
Certificate for the claim `m1` of `dev.fld.symmetry.tensor.one-coordinate-each`, stated in the
opening and in the section "Numbers that have not met".

`ℚ⟮√2⟯` is the field `ℚ(√2)` of real numbers. In the ring `R = ℚ(√2) ⊗ ℚ(√2)` the number `1/2` is
`(1/2 : ℚ) • 1`, and `1/4 · st` is `(1/4 : ℚ) • (s * t)`.
-/

open TensorProduct IntermediateField Module
open Arche.Lessons.First.W7Symmetry

/-- The products `1`, `s`, `t`, `st` are the basis of the atom `fld.symmetry.false-tensor`, in
another order. -/
theorem four_basis : ∃ B : Basis (Fin 4) ℚ (ℚ⟮√2⟯ ⊗[ℚ] ℚ⟮√2⟯), B 0 = 1 ∧
    B 1 = FalseTensor.s ⊗ₜ 1 ∧ B 2 = 1 ⊗ₜ FalseTensor.s ∧
    B 3 = (FalseTensor.s ⊗ₜ 1) * (1 ⊗ₜ FalseTensor.s) := by
  let n : Fin 2 × Fin 2 ≃ Fin 4 :=
    ⟨fun p => ![![0, 2], ![1, 3]] p.1 p.2, ![(0, 0), (1, 0), (0, 1), (1, 1)], by decide, by decide⟩
  refine ⟨FalseTensor.four.reindex n, ?_, ?_, ?_, ?_⟩ <;> rw [Basis.reindex_apply]
  · change FalseTensor.four (0, 0) = _
    simp [FalseTensor.four_apply, Algebra.TensorProduct.one_def]
  · change FalseTensor.four (1, 0) = _
    simp [FalseTensor.four_apply]
  · change FalseTensor.four (0, 1) = _
    simp [FalseTensor.four_apply]
  · change FalseTensor.four (1, 1) = _
    simp [FalseTensor.four_apply]

/-- The claim `m1`. -/
theorem certificate :
    -- `r` is the number `√2` as an element of `ℚ(√2)`
    (∀ r : ℚ⟮√2⟯, (r : ℝ) = √2 → ∀ s t e : ℚ⟮√2⟯ ⊗[ℚ] ℚ⟮√2⟯,
      s = r ⊗ₜ 1 → t = 1 ⊗ₜ r → e = (1 / 2 : ℚ) • 1 + (1 / 4 : ℚ) • (s * t) →
      s ^ 2 = 2 ∧ t ^ 2 = 2 ∧
      -- the four elements `1, s, t, st` are a basis
      (∃ B : Basis (Fin 4) ℚ (ℚ⟮√2⟯ ⊗[ℚ] ℚ⟮√2⟯), B 0 = 1 ∧ B 1 = s ∧ B 2 = t ∧ B 3 = s * t) ∧
      -- two elements that are not 0 with the product 0
      s - t ≠ 0 ∧ s + t ≠ 0 ∧ (s - t) * (s + t) = 0 ∧
      e ^ 2 = e) ∧
    -- in a field of characteristic 0
    ∀ (M : Type*) [Field M] [CharZero M] (s t e : M), s ^ 2 = 2 → t ^ 2 = 2 →
      e = 1 / 2 + 1 / 4 * (s * t) →
      e ^ 2 = e ∧ (t = s ∨ t = -s) ∧ (t = s → e = 1) ∧ (t = -s → e = 0) := by
  constructor
  · rintro r hr s t e rfl rfl rfl
    obtain rfl : r = FalseTensor.s := Subtype.ext hr
    have hs := FalseTensor.left_sq
    have ht := FalseTensor.right_sq
    refine ⟨hs, ht, four_basis, FalseTensor.u_ne, FalseTensor.v_ne, FalseTensor.uv, ?_⟩
    generalize (FalseTensor.s ⊗ₜ 1 : ℚ⟮√2⟯ ⊗[ℚ] ℚ⟮√2⟯) = s at *
    generalize (1 ⊗ₜ FalseTensor.s : ℚ⟮√2⟯ ⊗[ℚ] ℚ⟮√2⟯) = t at *
    have h : (s * t) * (s * t) = (4 : ℚ) • 1 := by
      have h4 : (4 : ℚ) • (1 : ℚ⟮√2⟯ ⊗[ℚ] ℚ⟮√2⟯) = 4 := by
        rw [ofNat_smul_eq_nsmul ℚ 4, nsmul_eq_mul, mul_one, Nat.cast_ofNat]
      rw [h4]
      linear_combination t ^ 2 * hs + 2 * ht
    rw [pow_two, add_mul, mul_add, mul_add]
    simp only [smul_mul_smul_comm, h, one_mul, mul_one, smul_smul]
    module
  · rintro M _ _ s t e hs ht rfl
    refine ⟨by linear_combination (1 / 16 : M) * t ^ 2 * hs + (1 / 8 : M) * ht,
      sq_eq_sq_iff_eq_or_eq_neg.1 (ht.trans hs.symm), ?_, ?_⟩
    · rintro rfl
      linear_combination (1 / 4 : M) * hs
    · rintro rfl
      linear_combination -(1 / 4 : M) * hs

end Arche.Developments.OneCoordinateEach.Claim1
