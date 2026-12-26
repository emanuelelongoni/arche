import Mathlib
open Matrix
namespace Arche.Lessons.Astra.ClaimsDevLinCanonicalPrimaryFourDerivatives2.Pairs

abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ
abbrev Vec := Fin 2 → ℝ

theorem two_parts :
    let T : Mat := !![1,3;2,0]
    let v : Vec := ![5,0]
    (T - 3) * (T + 2) = 0 ∧
    ∀ x y : Vec, (x + y = v ∧ T *ᵥ x = (3 : ℝ) • x ∧ T *ᵥ y = (-2 : ℝ) • y) ↔
      x = ![3,2] ∧ y = ![2,-2] := by
  dsimp only
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.ofNat_apply, Matrix.one_apply]
  intro x y
  constructor
  · rintro ⟨sum, hx, hy⟩
    have e₁ := congrFun sum 0
    have e₂ := congrFun sum 1
    have e₃ := congrFun hx 0
    have e₄ := congrFun hy 0
    norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at e₁ e₂ e₃ e₄
    constructor <;> ext i <;> fin_cases i <;> norm_num <;> linarith
  · rintro ⟨rfl,rfl⟩
    refine ⟨?_,?_,?_⟩ <;> ext i <;> fin_cases i <;>
      norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem hundredth_power :
    let A : Mat := !![0,1;-1,2]
    (A - 1)^2 = 0 ∧ A^100 = !![-99,100;-100,101] := by
  intro A
  have formula (n : ℕ) :
      A^n = !![1-(n : ℝ), (n : ℝ); -(n : ℝ),1+(n : ℝ)] := by
    induction n with
    | zero =>
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply]
    | succ n ih =>
      rw [pow_succ, ih]
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [A, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A, sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  · rw [formula]
    norm_num

end Arche.Lessons.Astra.ClaimsDevLinCanonicalPrimaryFourDerivatives2.Pairs
