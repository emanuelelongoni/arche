import Arche.Lessons.CliffordAlgebras.Modules

/-! Certificate for `x.ring.clifford.twelve.solution`: at most three anticommuting real
`12 × 12` matrices with the square `-1`. -/

namespace Arche.Lessons.CliffordAlgebras.Twelve

open Module Modules
open scoped Quaternion

/-- The units `i, j, k`. -/
def unit : Fin 3 → ℍ[ℝ] := ![⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩]

lemma unit_sq (a : Fin 3) : unit a * unit a = -1 := by
  fin_cases a <;> ext <;> simp [unit]

lemma unit_anti (a b : Fin 3) (h : a ≠ b) : unit a * unit b = -(unit b * unit a) := by
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl h | (ext <;> simp [unit])

/-- Step 1. Multiplication of all three coordinates of `ℍ³` from the left by a unit. -/
noncomputable def mult : ℍ[ℝ] →ₐ[ℝ] Module.End ℝ (Fin 3 → ℍ[ℝ]) :=
  Algebra.lsmul ℝ ℝ (Fin 3 → ℍ[ℝ])

lemma mult_apply (q : ℍ[ℝ]) (v : Fin 3 → ℍ[ℝ]) (c : Fin 3) : mult q v c = q * v c := rfl

/-- A basis of `ℍ³` over `ℝ`. -/
noncomputable def basis : Basis (Fin 12) ℝ (Fin 3 → ℍ[ℝ]) :=
  finBasisOfFinrankEq ℝ _ (by rw [finrank_pi_fintype]; simp [Quaternion.finrank_eq_four])

/-- The three matrices. -/
noncomputable def J (a : Fin 3) : Matrix (Fin 12) (Fin 12) ℝ :=
  LinearMap.toMatrixAlgEquiv basis (mult (unit a))

theorem three : (∀ a, J a * J a = -1) ∧ ∀ a b, a ≠ b → J a * J b = -(J b * J a) := by
  constructor
  · intro a
    rw [J, ← map_mul, ← map_mul, unit_sq, map_neg, map_neg, map_one, map_one]
  · intro a b h
    simp only [J, ← map_mul, unit_anti a b h, map_neg]

/-- Step 2. Four of the matrices would need `8 ∣ 12`. -/
theorem not_more {n : ℕ} (h : HasMatrices n 12) : n ≤ 3 := by
  by_contra hn
  obtain ⟨K, sq, anti⟩ := h
  have four : HasMatrices 4 12 := ⟨fun i => K (Fin.castLE (by omega) i), fun i => sq _,
    fun i l hil => anti _ _ fun e => hil (Fin.castLE_injective _ e)⟩
  have := (matrices_iff (by norm_num)).1 four
  norm_num [d] at this

/-- **`x.ring.clifford.twelve.solution`**. The greatest `n` is `3`, and the three matrices `J a`,
the multiplications by `i`, `j`, `k` on `ℍ³ = ℝ¹²`, are an example. -/
theorem twelve :
    IsGreatest {n : ℕ | ∃ J : Fin n → Matrix (Fin 12) (Fin 12) ℝ, (∀ i, J i * J i = -1) ∧
      ∀ i l, i ≠ l → J i * J l = -(J l * J i)} 3 ∧
    ((∀ a, J a * J a = -1) ∧ ∀ a b, a ≠ b → J a * J b = -(J b * J a)) :=
  ⟨⟨⟨J, three⟩, fun _ h => not_more h⟩, three⟩

end Arche.Lessons.CliffordAlgebras.Twelve
