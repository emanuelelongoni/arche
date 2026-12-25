import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Arche.Developments.MoveTheList.Claim1

/-!
Certificate for the claim `m1` of `dev.lin.annihilate.cyclic.move-the-list`, stated in the opening
and in the section "Moving is an operator". A list of real numbers is a function `ℕ → ℝ`; its places
are numbered from 0, as on the page.
-/

/-- The shift: it moves a list one place to the left, `(S x) m = x (m + 1)`. -/
def S : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) where
  toFun x m := x (m + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The list `x` follows the rule: each number is 5 times the one before it, minus 6 times the one
before that. -/
def Rule (x : ℕ → ℝ) : Prop := ∀ m, x (m + 2) = 5 * x (m + 1) - 6 * x m

/-- Two lists that follow the rule and agree in the places 0 and 1 are equal. -/
theorem Rule.ext {x y : ℕ → ℝ} (hx : Rule x) (hy : Rule y) (h0 : x 0 = y 0) (h1 : x 1 = y 1) :
    x = y := by
  have key : ∀ m, x m = y m ∧ x (m + 1) = y (m + 1) := by
    intro m
    induction m with
    | zero => exact ⟨h0, h1⟩
    | succ m ih => exact ⟨ih.2, by rw [hx m, hy m, ih.1, ih.2]⟩
  exact funext fun m => (key m).1

/-- The solutions of `S x = c x` are the multiples of the list of the powers of `c`. -/
theorem shift_eq_smul_iff (c : ℝ) (x : ℕ → ℝ) :
    S x = c • x ↔ ∃ a : ℝ, x = a • fun m => c ^ m := by
  constructor
  · intro h
    refine ⟨x 0, funext fun m => ?_⟩
    change x m = x 0 * c ^ m
    induction m with
    | zero => simp
    | succ m ih =>
      have hm : x (m + 1) = c * x m := congrFun h m
      rw [hm, ih]
      ring
  · rintro ⟨a, rfl⟩
    funext m
    change a * c ^ (m + 1) = c * (a * c ^ m)
    ring

/-- The claim `m1`. -/
theorem certificate (e : ℕ → ℝ) (he0 : e 0 = 0) (he1 : e 1 = 1) (he : Rule e) :
    -- the formula for the number in place `m`
    (∀ m, e m = 3 ^ m - 2 ^ m) ∧
    -- `e` and `S e` give every list that follows the rule
    (∀ x : ℕ → ℝ, Rule x → x = (x 1 - 5 * x 0) • e + x 0 • S e) ∧
    -- the solutions of `S x = 2 x` and of `S x = 3 x`
    (∀ x : ℕ → ℝ, S x = (2 : ℝ) • x ↔ ∃ a : ℝ, x = a • fun m => (2 : ℝ) ^ m) ∧
    (∀ x : ℕ → ℝ, S x = (3 : ℝ) • x ↔ ∃ a : ℝ, x = a • fun m => (3 : ℝ) ^ m) := by
  refine ⟨fun m => ?_, fun x hx => ?_, shift_eq_smul_iff 2, shift_eq_smul_iff 3⟩
  · refine congrFun (he.ext (y := fun m => 3 ^ m - 2 ^ m) (fun m => ?_) ?_ ?_) m
    · ring
    · simp [he0]
    · norm_num [he1]
  · refine hx.ext (fun m => ?_) ?_ ?_
    · change (x 1 - 5 * x 0) * e (m + 2) + x 0 * e (m + 1 + 2) =
        5 * ((x 1 - 5 * x 0) * e (m + 1) + x 0 * e (m + 1 + 1)) -
          6 * ((x 1 - 5 * x 0) * e m + x 0 * e (m + 1))
      linear_combination (x 1 - 5 * x 0) * he m + x 0 * he (m + 1)
    · change x 0 = (x 1 - 5 * x 0) * e 0 + x 0 * e 1
      rw [he0, he1]
      ring
    · change x 1 = (x 1 - 5 * x 0) * e 1 + x 0 * e 2
      have h2 : e 2 = 5 * e 1 - 6 * e 0 := he 0
      rw [h2, he0, he1]
      ring

end Arche.Developments.MoveTheList.Claim1
