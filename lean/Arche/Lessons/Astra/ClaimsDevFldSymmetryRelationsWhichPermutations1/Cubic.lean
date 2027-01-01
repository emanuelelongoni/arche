import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevFldSymmetryRelationsWhichPermutations1.Cubic

variable {K : Type*} [Field K] [CharZero K]

/-- The order a, b, d of the three roots. -/
noncomputable def roots (a : K) : Fin 3 → K := ![a, a^2-2, -a-(a^2-2)]

private theorem distinct (a : K) (ha : a^3 - 3*a + 1 = 0) :
    Function.Injective (roots a) := by
  let b := a^2-2
  let d := -a-b
  have prod : (a-b)*(b-d)*(d-a) = -9 := by
    unfold d b
    linear_combination (2*a^3 + 3*a^2 - 9*a - 7) * ha
  have nz : (a-b)*(b-d)*(d-a) ≠ 0 := by rw [prod]; norm_num
  simp only [mul_ne_zero_iff, sub_ne_zero] at nz
  obtain ⟨⟨ab,bd⟩,da⟩ := nz
  intro i j
  change (![a,b,d] : Fin 3 → K) i = (![a,b,d] : Fin 3 → K) j → i = j
  fin_cases i <;> fin_cases j <;> simp [ab,ab.symm,bd,bd.symm,da,da.symm]

omit [CharZero K] in
private theorem advance (a : K) (ha : a^3 - 3*a + 1 = 0) (i : Fin 3) :
    roots a (i+1) = roots a i ^ 2 - 2 := by
  fin_cases i
  · rfl
  · change -a-(a^2-2) = (a^2-2)^2-2
    linear_combination -a * ha
  · change a = (-a-(a^2-2))^2-2
    linear_combination -(a+2) * ha

def Claim : Prop :=
  ∀ (F : Type*) [Field F] [CharZero F] (a : F), a^3 - 3*a + 1 = 0 → ∀ σ : Equiv.Perm (Fin 3),
    roots a (σ 1) = roots a (σ 0)^2 - 2 ↔
      σ = 1 ∨ σ = c[0,1,2] ∨ σ = c[0,2,1]

theorem proof : Claim := by
  intro F _ _ a ha σ
  rw [← advance a ha, (distinct a ha).eq_iff]
  exact (show ∀ p : Equiv.Perm (Fin 3), p 1 = p 0 + 1 ↔
    p = 1 ∨ p = c[0,1,2] ∨ p = c[0,2,1] by decide) σ

end Arche.Lessons.Astra.ClaimsDevFldSymmetryRelationsWhichPermutations1.Cubic
