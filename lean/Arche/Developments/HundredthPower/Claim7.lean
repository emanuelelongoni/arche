import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace Arche.Developments.HundredthPower.Claim7

/-!
Certificate for the claim `m7` of `dev.lin.annihilate.nilpotent.hundredth-power`, stated in the opening
pause. The integers modulo 4 are `ZMod 4`.
-/

/-- Modulo 2 every 2 by 2 matrix `B` has `B ^ 2 = 0` or `B ^ 7 = B`. -/
theorem mod_two (B : Matrix (Fin 2) (Fin 2) (ZMod 2)) : B ^ 2 = 0 ∨ B ^ 7 = B := by
  have h : ∀ a b c d : ZMod 2,
      !![a, b; c, d] ^ 2 = 0 ∨ !![a, b; c, d] ^ 7 = !![a, b; c, d] := by decide
  rw [Matrix.eta_fin_two B]
  exact h _ _ _ _

/-- If a power of a 2 by 2 matrix modulo 2 is 0, its square is 0. -/
theorem sq_mod_two (B : Matrix (Fin 2) (Fin 2) (ZMod 2)) (k : ℕ) (h : B ^ k = 0) : B ^ 2 = 0 := by
  refine (mod_two B).elim id fun e => ?_
  -- multiplying by `B ^ 6` again and again changes nothing, but leads to `0`
  have per : ∀ m : ℕ, B ^ (6 * m + 1) = B := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [show 6 * (m + 1) + 1 = (6 * m + 1) + 6 by ring, pow_add, ih, ← pow_succ', e]
  have : B = 0 := by
    rw [← per k, show 6 * k + 1 = k + (5 * k + 1) by ring, pow_add, h, zero_mul]
  rw [this, zero_pow two_ne_zero]

/-- The claim `m7`. The last two conjuncts show that the exponent 4 cannot be made smaller. -/
theorem certificate :
    (∀ (A : Matrix (Fin 2) (Fin 2) (ZMod 4)) (k : ℕ), 1 ≤ k → A ^ k = 0 → A ^ 4 = 0) ∧
    (!![0, 1; 2, 0] : Matrix (Fin 2) (Fin 2) (ZMod 4)) ^ 3 ≠ 0 ∧
    (!![0, 1; 2, 0] : Matrix (Fin 2) (Fin 2) (ZMod 4)) ^ 4 = 0 := by
  refine ⟨fun A k _ h => ?_, by decide, by decide⟩
  let f : ZMod 4 →+* ZMod 2 := ZMod.castHom (by norm_num) (ZMod 2)
  -- modulo 2 the square is 0, so every entry of `A ^ 2` is 0 or 2
  have h2 : f.mapMatrix (A ^ 2) = 0 := by
    rw [map_pow]
    exact sq_mod_two _ k (by rw [← map_pow, h, map_zero])
  have even : ∀ i j, f ((A ^ 2) i j) = 0 := fun i j => congrFun (congrFun h2 i) j
  have key : ∀ x y : ZMod 4, f x = 0 → f y = 0 → x * y = 0 := by decide
  rw [show A ^ 4 = A ^ 2 * A ^ 2 from pow_add A 2 2]
  ext i j
  rw [Matrix.mul_apply]
  exact Finset.sum_eq_zero fun l _ => key _ _ (even i l) (even l j)

end Arche.Developments.HundredthPower.Claim7
