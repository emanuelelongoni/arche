import Mathlib

namespace Arche.Lessons.Astra.ClaimsLinCharpolyCayleyHamilton2.Bench
noncomputable section
open Matrix Polynomial

theorem bench :
    (∀ {R : Type*} [Ring R] (a d : R), a*d ≠ d*a →
      let A : Matrix (Fin 2) (Fin 2) R := !![a,0;0,d]
      let E := A^2 - (a+d) • A + (a*d) • (1 : Matrix (Fin 2) (Fin 2) R)
      E 0 0 = a*d-d*a ∧ E ≠ 0) ∧
    ∀ {R : Type*} [CommRing R],
      let A : Matrix (Fin 2) (Fin 2) R := !![0,1;1,0]
      let B := A.charmatrix
      let p := B 0 0 * B 1 1 + B 0 1 * B 1 0
      p = X^2+1 ∧ aeval A p = (2:ℕ) • (1 : Matrix (Fin 2) (Fin 2) R) ∧
      aeval (0 : Matrix (Fin 2) (Fin 2) R) (1 : Matrix (Fin 2) (Fin 2) R).charpoly = 1 := by
  constructor
  · intro R inst a d ne A E
    have e : E 0 0 = a*d-d*a := by
      simp [E,A,pow_two,add_mul]
      abel
    exact ⟨e,fun h => (sub_ne_zero.mpr ne) (e.symm.trans (by rw [h]; rfl))⟩
  intro R inst A B p
  have e : p = X^2+1 := by simp [p,B,A,charmatrix,pow_two]
  refine ⟨e,?_,?_⟩
  · have sq : A^2 = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A,pow_two,Matrix.mul_apply,Fin.sum_univ_two]
    rw [e,map_add,map_pow,aeval_X,map_one,sq,two_smul]
  simp [Matrix.charpoly_one]
end
end Arche.Lessons.Astra.ClaimsLinCharpolyCayleyHamilton2.Bench
