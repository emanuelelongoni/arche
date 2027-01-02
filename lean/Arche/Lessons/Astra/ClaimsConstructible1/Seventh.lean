import Arche.Lessons.Astra.ClaimsConstructible1.Folds

set_option autoImplicit false
noncomputable section
namespace Arche.Lessons.Astra.ClaimsConstructible1.Seventh
open Arche.Lessons.Astra.ClaimsConstructible1.Folds
open IntermediateField Polynomial

/-- Unit vector after a fraction of one full positive turn. -/
def turn (r : ℚ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * r)

lemma primitive {n : ℕ} (hn : n ≠ 0) : IsPrimitiveRoot (turn (1/n)) n := by
  simpa [turn,div_eq_mul_inv] using Complex.isPrimitiveRoot_exp n hn

lemma angles :
    (1/21 : ℚ) = 1/3 - 2/7 ∧
    turn (1/21) = turn (1/3) / turn (1/7)^2 ∧
    turn (1/21)^3 = turn (1/7) := by
  refine ⟨by norm_num, ?_, ?_⟩
  · unfold turn
    rw [← Complex.exp_natCast_mul, ← Complex.exp_sub]
    congr 1
    push_cast
    ring
  · unfold turn
    rw [← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring

lemma triangle : turn (1/3)^2 + turn (1/3) + 1 = 0 := by
  have hp : IsPrimitiveRoot (turn (1/3)) 3 := by
    simpa using primitive (n := 3) (by decide)
  apply mul_left_cancel₀ (sub_ne_zero.mpr (hp.ne_one (by decide)))
  rw [mul_zero]
  linear_combination hp.pow_eq_one

/-- The given ray meets the unit circle at the supplied seventh root.
The equilateral-triangle rotation requires just one quadratic adjunction. -/
lemma construction : Reached ℚ⟮turn (1/7)⟯ 2 (turn (1/21)) := by
  let F := ℚ⟮turn (1/7)⟯
  let f : F[X] := X^2 + X + 1
  have nf : f ≠ 0 := by
    intro h
    have he := congrArg (eval (0:F)) h
    simp [f] at he
  have hd : f.natDegree ≤ 2 := by unfold f; compute_degree
  have h : aeval (turn (1/3)) f = 0 := by simpa [f] using triangle
  refine ⟨_, Tower.root (F := F) .base _ f nf hd h, ?_⟩
  rw [angles.2.1]
  change _ ∈ F⟮turn (1/3)⟯
  apply div_mem (mem_adjoin_simple_self _ _)
  apply pow_mem
  exact (F⟮turn (1/3)⟯).algebraMap_mem (⟨_,mem_adjoin_simple_self _ _⟩ : F)

lemma impossible : ¬ Reached ⊥ 2 (turn (1/7)) := by
  intro h
  have hp : IsPrimitiveRoot (turn (1/7)) 7 := by
    simpa using primitive (n := 7) (by decide)
  have := (polygon (by decide) hp h).2 3 (by decide) (by decide)
  omega

theorem certificate :
    (1/21 : ℚ) = 1/3 - 2/7 ∧ turn (1/21) = turn (1/3) / turn (1/7)^2 ∧
    turn (1/21)^3 = turn (1/7) ∧ Reached ℚ⟮turn (1/7)⟯ 2 (turn (1/21)) ∧
    ¬ Reached ⊥ 2 (turn (1/7)) :=
  ⟨angles.1,angles.2.1,angles.2.2,construction,impossible⟩

end Arche.Lessons.Astra.ClaimsConstructible1.Seventh
