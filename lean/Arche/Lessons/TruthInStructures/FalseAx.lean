import Mathlib
namespace Arche.Lessons.TruthInStructures.FalseAx
open Polynomial
/-- logic.models.false-ax-rational.witness -/
theorem cube : ∃ f : ℚ[X], Function.Injective (fun x => f.eval x) ∧
    ¬ Function.Surjective (fun x => f.eval x) := by
  refine ⟨X ^ 3, ?_, ?_⟩
  · simp only [eval_pow, eval_X]
    exact (show StrictMono (fun x : ℚ => x ^ 3) from
      (show Odd 3 by decide).strictMono_pow).injective
  · intro h
    obtain ⟨x,hx⟩ := h 2
    simp only [eval_pow, eval_X] at hx
    have e := congrArg (padicValRat 2) hx
    rw [padicValRat.pow, show (2 : ℚ) = ↑(2 : ℕ) by norm_num,
      padicValRat.self (by decide : 1 < 2)] at e
    norm_num at e
    omega

/-- logic.models.false-ax-rational.witness, behaviour after algebraic closure. -/
theorem witness :
    (∃ f : ℚ[X], Function.Injective (fun x => f.eval x) ∧
      ¬ Function.Surjective (fun x => f.eval x)) ∧
    Function.Surjective (fun x : AlgebraicClosure ℚ => x ^ 3) ∧
    ¬ Function.Injective (fun x : AlgebraicClosure ℚ => x ^ 3) := by
  refine ⟨cube,fun x => IsAlgClosed.exists_pow_nat_eq x (by decide),?_⟩
  obtain ⟨z,h⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure ℚ) 3
  intro inj
  exact h.ne_one (by decide) (inj (show z ^ 3 = 1 ^ 3 by rw [h.pow_eq_one,one_pow]))

end Arche.Lessons.TruthInStructures.FalseAx
