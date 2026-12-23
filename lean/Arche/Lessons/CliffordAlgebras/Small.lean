import Arche.Lessons.CliffordAlgebras.Periodicity
import Mathlib.RingTheory.TensorProduct.Pi

/-! Certificate for `ring.clifford.small.proof`: the table of the real Clifford algebras. -/

namespace Arche.Lessons.CliffordAlgebras.Small

open CliffordAlgebra Module Universal SharedA Defs Periodicity
open scoped TensorProduct Quaternion

/-! ### Step 1: at most one generator -/

theorem C_zero : Nonempty (C 0 ≃ₐ[ℝ] ℝ) := by
  obtain ⟨F, -⟩ := lift_C (n := 0) (A := ℝ) Fin.elim0 (fun i => i.elim0) (fun i => i.elim0)
  obtain ⟨T, -⟩ := equiv_of_surj F (fun r => ⟨algebraMap ℝ _ r, F.commutes r⟩)
    (by rw [finrank_C, finrank_self, pow_zero]) (by rw [finrank_C]; positivity)
  exact ⟨T⟩

theorem C'_zero : Nonempty (C' 0 ≃ₐ[ℝ] ℝ) := by
  obtain ⟨F, -⟩ := lift_C' (n := 0) (A := ℝ) Fin.elim0 (fun i => i.elim0) (fun i => i.elim0)
  obtain ⟨T, -⟩ := equiv_of_surj F (fun r => ⟨algebraMap ℝ _ r, F.commutes r⟩)
    (by rw [finrank_C', finrank_self, pow_zero]) (by rw [finrank_C']; positivity)
  exact ⟨T⟩

/-- `e_1 ↦ i`. -/
theorem C_one : Nonempty (C 1 ≃ₐ[ℝ] ℂ) := by
  obtain ⟨F, hF⟩ := lift_C (n := 1) (fun _ => Complex.I) (fun i => Complex.I_mul_I)
    (fun i j h => absurd (Subsingleton.elim i j) h)
  obtain ⟨T, -⟩ := equiv_of_surj F (fun z => ⟨z.re • 1 + z.im • e 0, by
      simp only [map_add, map_smul, map_one, hF]
      apply Complex.ext <;> simp⟩)
    (by rw [finrank_C, Complex.finrank_real_complex, pow_one]) (by rw [finrank_C]; positivity)
  exact ⟨T⟩

/-- `e_1 ↦ (1, -1)`. -/
theorem C'_one : Nonempty (C' 1 ≃ₐ[ℝ] ℝ × ℝ) := by
  obtain ⟨F, hF⟩ := lift_C' (n := 1) (fun _ => ((1, -1) : ℝ × ℝ)) (fun i => by ext <;> simp)
    (fun i j h => absurd (Subsingleton.elim i j) h)
  obtain ⟨T, -⟩ := equiv_of_surj F (fun z => ⟨((z.1 + z.2) / 2) • 1 + ((z.1 - z.2) / 2) • e' 0, by
      simp only [map_add, map_smul, map_one, hF]
      ext <;> simp <;> ring⟩)
    (by rw [finrank_C', finrank_prod, finrank_self]; norm_num) (by rw [finrank_C']; positivity)
  exact ⟨T⟩

/-! ### Step 2: three products

`M_m(A) ⊗ M_l(ℝ) ≅ M_{ml}(A)` is `SharedA.matTensorReal`, and `ℍ ⊗ ℍ ≅ M_4(ℝ)` is
`Periodicity.quat_quat`. -/

/-- `ℂ ⊗ ℍ ≅ M_2(ℂ)`, from `C_2 ≅ ℍ` and part (d) for `n = 0`. -/
theorem complex_quat : Nonempty (ℂ ⊗[ℝ] ℍ[ℝ] ≃ₐ[ℝ] Mat 2 ℂ) := by
  obtain ⟨P⟩ := (periodicity 0).1.1
  obtain ⟨Z'⟩ := C'_zero
  obtain ⟨Z⟩ := C_zero
  obtain ⟨D⟩ := (periodicity 0).2.2.2
  let Q : C 2 ≃ₐ[ℝ] ℍ[ℝ] := P.trans <|
    (Algebra.TensorProduct.congr Z' AlgEquiv.refl).trans (Algebra.TensorProduct.lid ℝ ℍ[ℝ])
  exact ⟨(Algebra.TensorProduct.congr AlgEquiv.refl Q.symm).trans <|
    (D.restrictScalars ℝ).trans
      ((Algebra.TensorProduct.congr AlgEquiv.refl Z).trans
        (Algebra.TensorProduct.rid ℝ ℝ ℂ)).mapMatrix⟩

/-- `(A × B) ⊗ D ≅ (A ⊗ D) × (B ⊗ D)`. -/
noncomputable def prodTensor (A B D : Type*) [Ring A] [Ring B] [Ring D] [Algebra ℝ A]
    [Algebra ℝ B] [Algebra ℝ D] : (A × B) ⊗[ℝ] D ≃ₐ[ℝ] (A ⊗[ℝ] D) × (B ⊗[ℝ] D) :=
  (Algebra.TensorProduct.comm ℝ (A × B) D).trans <|
    (Algebra.TensorProduct.prodRight ℝ ℝ D A B).trans <|
      AlgEquiv.prodCongr (Algebra.TensorProduct.comm ℝ D A) (Algebra.TensorProduct.comm ℝ D B)

/-- `M_m(ℍ) ⊗ ℍ ≅ M_{4m}(ℝ)`. -/
theorem matQuat_quat (m : ℕ) : Nonempty (Mat m ℍ[ℝ] ⊗[ℝ] ℍ[ℝ] ≃ₐ[ℝ] Mat (m * 4) ℝ) := by
  obtain ⟨Q⟩ := quat_quat
  exact ⟨(matTensor ℍ[ℝ] ℍ[ℝ] m).trans <| Q.mapMatrix.trans (matMat ℝ m 4)⟩

/-! ### Step 3: the rows two to eight -/

/-- From an entry of the second column to the first column two rows lower. -/
theorem next_C {n : ℕ} {A B : Type*} [Ring A] [Algebra ℝ A] [Ring B] [Algebra ℝ B]
    (h : Nonempty (C' n ≃ₐ[ℝ] A)) (g : Nonempty (A ⊗[ℝ] ℍ[ℝ] ≃ₐ[ℝ] B)) :
    Nonempty (C (n + 2) ≃ₐ[ℝ] B) := by
  obtain ⟨T⟩ := h
  obtain ⟨S⟩ := g
  obtain ⟨P⟩ := (periodicity n).1.1
  exact ⟨P.trans <| (Algebra.TensorProduct.congr T AlgEquiv.refl).trans S⟩

/-- From an entry of the first column to the second column two rows lower. -/
theorem next_C' {n : ℕ} {A B : Type*} [Ring A] [Algebra ℝ A] [Ring B] [Algebra ℝ B]
    (h : Nonempty (C n ≃ₐ[ℝ] A)) (g : Nonempty (A ⊗[ℝ] Mat 2 ℝ ≃ₐ[ℝ] B)) :
    Nonempty (C' (n + 2) ≃ₐ[ℝ] B) := by
  obtain ⟨T⟩ := h
  obtain ⟨S⟩ := g
  obtain ⟨P⟩ := (periodicity n).1.2
  exact ⟨P.trans <| (Algebra.TensorProduct.congr T AlgEquiv.refl).trans S⟩

theorem C_two : Nonempty (C 2 ≃ₐ[ℝ] ℍ[ℝ]) :=
  next_C C'_zero ⟨Algebra.TensorProduct.lid ℝ ℍ[ℝ]⟩

theorem C'_two : Nonempty (C' 2 ≃ₐ[ℝ] Mat 2 ℝ) := next_C' C_zero ⟨tensorMat ℝ 2⟩

theorem C_three : Nonempty (C 3 ≃ₐ[ℝ] ℍ[ℝ] × ℍ[ℝ]) :=
  next_C C'_one ⟨(prodTensor ℝ ℝ ℍ[ℝ]).trans <| AlgEquiv.prodCongr
    (Algebra.TensorProduct.lid ℝ ℍ[ℝ]) (Algebra.TensorProduct.lid ℝ ℍ[ℝ])⟩

theorem C'_three : Nonempty (C' 3 ≃ₐ[ℝ] Mat 2 ℂ) := next_C' C_one ⟨tensorMat ℂ 2⟩

theorem C_four : Nonempty (C 4 ≃ₐ[ℝ] Mat 2 ℍ[ℝ]) := next_C C'_two ⟨realQuat⟩

theorem C'_four : Nonempty (C' 4 ≃ₐ[ℝ] Mat 2 ℍ[ℝ]) := next_C' C_two ⟨tensorMat ℍ[ℝ] 2⟩

theorem C_five : Nonempty (C 5 ≃ₐ[ℝ] Mat 4 ℂ) := by
  obtain ⟨Q⟩ := complex_quat
  exact next_C C'_three ⟨(matTensor ℂ ℍ[ℝ] 2).trans <| Q.mapMatrix.trans (matMat ℂ 2 2)⟩

theorem C'_five : Nonempty (C' 5 ≃ₐ[ℝ] Mat 2 ℍ[ℝ] × Mat 2 ℍ[ℝ]) :=
  next_C' C_three ⟨(prodTensor ℍ[ℝ] ℍ[ℝ] (Mat 2 ℝ)).trans <| AlgEquiv.prodCongr
    (tensorMat ℍ[ℝ] 2) (tensorMat ℍ[ℝ] 2)⟩

theorem C_six : Nonempty (C 6 ≃ₐ[ℝ] Mat 8 ℝ) := next_C C'_four (matQuat_quat 2)

theorem C'_six : Nonempty (C' 6 ≃ₐ[ℝ] Mat 4 ℍ[ℝ]) := next_C' C_four ⟨matTensorReal ℍ[ℝ] 2 2⟩

theorem C_seven : Nonempty (C 7 ≃ₐ[ℝ] Mat 8 ℝ × Mat 8 ℝ) := by
  obtain ⟨Q⟩ := matQuat_quat 2
  exact next_C C'_five ⟨(prodTensor (Mat 2 ℍ[ℝ]) (Mat 2 ℍ[ℝ]) ℍ[ℝ]).trans <| AlgEquiv.prodCongr Q Q⟩

theorem C'_seven : Nonempty (C' 7 ≃ₐ[ℝ] Mat 8 ℂ) := next_C' C_five ⟨matTensorReal ℂ 4 2⟩

theorem C_eight : Nonempty (C 8 ≃ₐ[ℝ] Mat 16 ℝ) := next_C C'_six (matQuat_quat 4)

theorem C'_eight : Nonempty (C' 8 ≃ₐ[ℝ] Mat 16 ℝ) := next_C' C_six ⟨matTensorReal ℝ 8 2⟩

/-! ### Step 4: eight more generators in the second column -/

/-- `C'_{n+4} ≅ C'_n ⊗ M_2(ℍ)`. -/
theorem add_four' (n : ℕ) : Nonempty (C' (n + 4) ≃ₐ[ℝ] C' n ⊗[ℝ] Mat 2 ℍ[ℝ]) := by
  obtain ⟨T⟩ := (periodicity (n + 2)).1.2
  obtain ⟨S⟩ := (periodicity n).1.1
  exact ⟨T.trans <| (Algebra.TensorProduct.congr S AlgEquiv.refl).trans <|
    (Algebra.TensorProduct.assoc ℝ ℝ ℝ (C' n) ℍ[ℝ] (Mat 2 ℝ)).trans <|
      Algebra.TensorProduct.congr AlgEquiv.refl (tensorMat ℍ[ℝ] 2)⟩

/-- `C'_{n+8} ≅ M_16(C'_n)`. -/
theorem add_eight' (n : ℕ) : Nonempty (C' (n + 8) ≃ₐ[ℝ] Mat 16 (C' n)) := by
  obtain ⟨T⟩ := add_four' (n + 4)
  obtain ⟨S⟩ := add_four' n
  obtain ⟨R⟩ := matQuat_sq
  exact ⟨T.trans <| (Algebra.TensorProduct.congr S AlgEquiv.refl).trans <|
    (Algebra.TensorProduct.assoc ℝ ℝ ℝ (C' n) (Mat 2 ℍ[ℝ]) (Mat 2 ℍ[ℝ])).trans <|
      (Algebra.TensorProduct.congr AlgEquiv.refl R).trans (tensorMat (C' n) 16)⟩

/-- **`ring.clifford.small.proof`**. The nine rows of the table, first column and then second
column in each row; the dimensions; and the passage to larger `n` in both columns. -/
theorem small :
    (Nonempty (C 0 ≃ₐ[ℝ] ℝ) ∧ Nonempty (C' 0 ≃ₐ[ℝ] ℝ)) ∧
    (Nonempty (C 1 ≃ₐ[ℝ] ℂ) ∧ Nonempty (C' 1 ≃ₐ[ℝ] ℝ × ℝ)) ∧
    (Nonempty (C 2 ≃ₐ[ℝ] ℍ[ℝ]) ∧ Nonempty (C' 2 ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)) ∧
    (Nonempty (C 3 ≃ₐ[ℝ] ℍ[ℝ] × ℍ[ℝ]) ∧ Nonempty (C' 3 ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ)) ∧
    (Nonempty (C 4 ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℍ[ℝ]) ∧
      Nonempty (C' 4 ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℍ[ℝ])) ∧
    (Nonempty (C 5 ≃ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℂ) ∧
      Nonempty (C' 5 ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℍ[ℝ] × Matrix (Fin 2) (Fin 2) ℍ[ℝ])) ∧
    (Nonempty (C 6 ≃ₐ[ℝ] Matrix (Fin 8) (Fin 8) ℝ) ∧
      Nonempty (C' 6 ≃ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℍ[ℝ])) ∧
    (Nonempty (C 7 ≃ₐ[ℝ] Matrix (Fin 8) (Fin 8) ℝ × Matrix (Fin 8) (Fin 8) ℝ) ∧
      Nonempty (C' 7 ≃ₐ[ℝ] Matrix (Fin 8) (Fin 8) ℂ)) ∧
    (Nonempty (C 8 ≃ₐ[ℝ] Matrix (Fin 16) (Fin 16) ℝ) ∧
      Nonempty (C' 8 ≃ₐ[ℝ] Matrix (Fin 16) (Fin 16) ℝ)) ∧
    (∀ n, finrank ℝ (C n) = 2 ^ n ∧ finrank ℝ (C' n) = 2 ^ n) ∧
    (∀ n, Nonempty (C (n + 8) ≃ₐ[ℝ] Matrix (Fin 16) (Fin 16) (C n)) ∧
      Nonempty (C' (n + 8) ≃ₐ[ℝ] Matrix (Fin 16) (Fin 16) (C' n))) :=
  ⟨⟨C_zero, C'_zero⟩, ⟨C_one, C'_one⟩, ⟨C_two, C'_two⟩, ⟨C_three, C'_three⟩, ⟨C_four, C'_four⟩,
    ⟨C_five, C'_five⟩, ⟨C_six, C'_six⟩, ⟨C_seven, C'_seven⟩, ⟨C_eight, C'_eight⟩,
    fun n => ⟨finrank_C n, finrank_C' n⟩, fun n => ⟨(periodicity n).2.2.1, add_eight' n⟩⟩

end Arche.Lessons.CliffordAlgebras.Small
