import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevModScalarsOneModuleForgetTheOperator2.Diagonal

open Matrix Polynomial

abbrev Mat := Matrix (Fin 3) (Fin 3) ℚ

def T : Mat := diagonal ![1, 1, 2]
def swap : Mat := !![0, 1, 0; 1, 0, 0; 0, 0, 1]

def InT (A : Mat) : Prop := ∃ p : ℚ[X], aeval T p = A

private theorem eval_diag (d : Fin 3 → ℚ) (p : ℚ[X]) :
    aeval (diagonal d) p = diagonal (fun i => p.eval (d i)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, hp, hq, diagonal_add]
    simp only [eval_add]
  | monomial k a =>
    rw [aeval_monomial, ← Algebra.smul_def, diagonal_pow, ← diagonal_smul]
    simp only [eval_monomial]
    rfl

/-- Linear interpolation suffices because the two distinct eigenvalues
are one unit apart. -/
theorem classify (A : Mat) : InT A ↔ ∃ a b : ℚ, A = diagonal ![a, a, b] := by
  constructor
  · rintro ⟨p,rfl⟩
    refine ⟨p.eval 1,p.eval 2,?_⟩
    rw [T,eval_diag]
    congr 1
    funext i
    fin_cases i <;> rfl
  · rintro ⟨a,b,rfl⟩
    refine ⟨C a + C (b-a) * (X-1), ?_⟩
    rw [T,eval_diag]
    congr 1
    funext i
    fin_cases i <;> norm_num

theorem certificate :
    (∀ A : Mat, InT A ↔ ∃ a b : ℚ, A = diagonal ![a, a, b]) ∧
    InT (diagonal ![7,7,0]) ∧ ¬ InT (diagonal ![1,2,3]) ∧
    ¬ InT swap ∧ InT 1 ∧
    Commute (diagonal ![1,2,3]) T ∧ Commute swap T ∧
    ¬ Commute (diagonal ![1,2,3]) swap ∧
    (∀ d : Fin 3 → ℚ, swap ≠ diagonal d) := by
  have off : ∀ d : Fin 3 → ℚ, swap ≠ diagonal d := by
    intro d h
    have e := congrArg (fun A : Mat => A 0 1) h
    norm_num [swap, diagonal_apply] at e
  refine ⟨classify,(classify _).mpr ⟨7,0,rfl⟩,?_,?_,⟨1,map_one _⟩,?_,?_,?_,off⟩
  · intro h
    obtain ⟨a,b,e⟩ := (classify _).mp h
    have e0 := congrArg (fun A : Mat => A 0 0) e
    have e1 := congrArg (fun A : Mat => A 1 1) e
    norm_num at e0 e1
    linarith
  · intro h
    obtain ⟨a,b,e⟩ := (classify _).mp h
    exact off _ e
  · change _ * T = T * _
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [T, diagonal_apply]
  · change swap * T = T * swap
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [T, swap]
  · intro h
    have e := congrArg (fun A : Mat => A 0 1) h.eq
    norm_num [swap] at e

end Arche.Lessons.Astra.ClaimsDevModScalarsOneModuleForgetTheOperator2.Diagonal
