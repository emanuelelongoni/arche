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

def Diagonalizable (D : Mat) : Prop :=
  ∃ P Q : Mat, P * Q = 1 ∧ Q * P = 1 ∧ ∃ f : Fin 2 → ℝ, Q * D * P = diagonal f

theorem right_pair :
    let T : Mat := !![1,1;0,2]
    ∀ D N : Mat, (T = D + N ∧ Diagonalizable D ∧ IsNilpotent N ∧ Commute D N) ↔
      D = T ∧ N = 0 := by
  intro T D N
  constructor
  · rintro ⟨eq,_,⟨k,hk⟩,comm⟩
    have hc : T * N = N * T := by rw [eq, add_mul, mul_add, comm.eq]
    have h₀ := congrArg (fun M : Mat => M 0 0) hc
    have h₁ := congrArg (fun M : Mat => M 0 1) hc
    norm_num [T, Matrix.mul_apply, Fin.sum_univ_two] at h₀ h₁
    have hp (n : ℕ) : (N^n) 1 0 = 0 ∧ (N^n) 0 0 = (N 0 0)^n ∧ (N^n) 1 1 = (N 1 1)^n := by
      induction n with
      | zero => simp
      | succ n ih =>
        simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, ih.1, ih.2.1, ih.2.2, h₀]
    have a := (hp k).2.1
    have b := (hp k).2.2
    rw [hk, Matrix.zero_apply] at a b
    have u := eq_zero_of_pow_eq_zero a.symm
    have v := eq_zero_of_pow_eq_zero b.symm
    have hN : N = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num <;> linarith
    exact ⟨by simpa [hN] using eq.symm, hN⟩
  · rintro ⟨rfl,rfl⟩
    refine ⟨by simp, ?_, ⟨1,pow_one _⟩, Commute.zero_right _⟩
    refine ⟨!![1,1;0,1], !![1,-1;0,1], ?_, ?_, ![1,2], ?_⟩ <;>
      ext i j <;> fin_cases i <;> fin_cases j <;>
        norm_num [T, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Matrix.diagonal_apply]

end Arche.Lessons.Astra.ClaimsDevLinCanonicalPrimaryFourDerivatives2.Pairs
