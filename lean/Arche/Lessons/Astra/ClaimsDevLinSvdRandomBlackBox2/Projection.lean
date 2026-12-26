import Mathlib

open Matrix
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevLinSvdRandomBlackBox2.Projection

abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ
abbrev Vec := Fin 2 → ℝ

def A : Mat := !![2,0; 0,1]
def answer : Vec := A *ᵥ ![1,2]
def PA : Mat := !![1, 1/2; 1, 1/2]

def err (v w : Vec) : ℝ := ∑ i, (v i - w i)^2

/-- The displayed replacements lie on the answer line and strictly improve on
every other point of that line. -/
theorem error_from_one_point :
    answer = ![2,2] ∧
    (∀ j, (∃ t : ℝ, PA.col j = t • answer) ∧
      ∀ t : ℝ, t • answer ≠ PA.col j →
        err (A.col j) (PA.col j) < err (A.col j) (t • answer)) ∧
    2 * (∑ i, ∑ j, ((A - PA) i j)^2) = 5 := by
  have ha : answer = ![2,2] := by
    ext i
    fin_cases i <;> norm_num [answer,A,mulVec,dotProduct,Fin.sum_univ_two]
  refine ⟨ha, ?_, by norm_num [Fin.sum_univ_two,A,PA]⟩
  rw [ha]
  intro j
  fin_cases j
  · refine ⟨⟨1/2, ?_⟩, ?_⟩
    · ext i
      fin_cases i <;> norm_num [PA,col]
    intro t ht
    have ne : t - 1/2 ≠ 0 := by
      intro h
      rw [sub_eq_zero.mp h] at ht
      apply ht
      ext i
      fin_cases i <;> norm_num [PA,col]
    norm_num [err, Fin.sum_univ_two, A, PA, col]
    nlinarith [sq_pos_of_ne_zero ne]
  · refine ⟨⟨1/4, ?_⟩, ?_⟩
    · ext i
      fin_cases i <;> norm_num [PA,col]
    intro t ht
    have ne : t - 1/4 ≠ 0 := by
      intro h
      rw [sub_eq_zero.mp h] at ht
      apply ht
      ext i
      fin_cases i <;> norm_num [PA,col]
    norm_num [err, Fin.sum_univ_two, A, PA, col]
    nlinarith [sq_pos_of_ne_zero ne]


/-- The extra comparison in the explanation. Every line through the origin
has a unit direction. The first axis attains the lower bound. -/
theorem best_line :
    (∀ u : Vec, (∑ i, u i ^ 2) = 1 → ∀ t s : ℝ,
      1 ≤ err (A.col 0) (t • u) + err (A.col 1) (s • u)) ∧
    err (A.col 0) ((2 : ℝ) • ![1,0]) + err (A.col 1) ((0 : ℝ) • ![1,0]) = 1 := by
  constructor
  · intro u hu t s
    rw [Fin.sum_univ_two] at hu
    norm_num [err, Fin.sum_univ_two, A, col]
    have h := add_nonneg (sq_nonneg (t - 2*u 0)) (sq_nonneg (s - u 1))
    have ht := congrArg (fun r : ℝ => (t^2 + s^2 - 4) * r) hu
    nlinarith [sq_nonneg (u 1)]
  · norm_num [err, Fin.sum_univ_two, A, col]

end Arche.Lessons.Astra.ClaimsDevLinSvdRandomBlackBox2.Projection
