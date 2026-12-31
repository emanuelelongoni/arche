import Arche.Lessons.First.W6Modules.Natural
import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevModScalarsRulesEndlessFactorials2.Additive
open Arche.Lessons.First.W6Modules.Natural

universe u

abbrev S := Matrix (Fin 2) (Fin 2) ℤ

lemma nonlinear : ∃ t : Family S, Respected t ∧ ∃ a x : S, t S (a • x) ≠ a • t S x := by
  let r : S := !![1, 0; 0, 0]
  let a : S := !![0, 1; 0, 0]
  refine ⟨mult r, mult_respected r, a, 1, ?_⟩
  change r * (a * 1) ≠ a * (r * 1)
  rw [mul_one, mul_one]
  intro h
  have e := congrArg (fun m : S => m 0 1) h
  simp [Matrix.mul_apply, Fin.sum_univ_two, a, r] at e

lemma noBasis : ¬ Module.Free ℤ (ZMod 2) := by
  intro h
  have e : (2:ℤ) • (1 : ZMod 2) = 0 := by decide
  exact one_ne_zero ((smul_eq_zero.mp e).resolve_left (by decide))

theorem certificate {R : Type u} [Ring R]
    (t : ∀ (M : Type u) [AddCommGroup M] [Module R M], M → M)
    (ht : ∀ (M N : Type u) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
      (f : M →ₗ[R] N) (m : M), f (t M m) = t N (f m)) :
    (∀ (M : Type u) [AddCommGroup M] [Module R M] (m : M), t M m = t R 1 • m) ∧
    (∀ (M : Type u) [AddCommGroup M] [Module R M] (m n : M),
      t M (m + n) = t M m + t M n) ∧
    (∃ w : Family S, Respected w ∧ ∃ a x : S, w S (a • x) ≠ a • w S x) ∧
    ¬ Module.Free ℤ (ZMod 2) := by
  refine ⟨value t ht, ?_, nonlinear, noBasis⟩
  intro M _ _ m n
  rw [value t ht M (m+n), value t ht M m, value t ht M n, smul_add]

end Arche.Lessons.Astra.ClaimsDevModScalarsRulesEndlessFactorials2.Additive
