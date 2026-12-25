import Mathlib.Analysis.Complex.Basic

set_option autoImplicit false

namespace Arche.Developments.SixPromises.Claim15

/-!
Certificate for the claim `m15` of `dev.ana.line.equivalent-forms.six-promises`, the problem "No other
way to look at it".
-/

/-- The claim `m15`. -/
theorem certificate :
    (∀ f : ℝ → ℝ, (∀ x y, f (x + y) = f x + f y) → (∀ x y, f (x * y) = f x * f y) →
      (¬ ∀ x, f x = 0) → ∀ x, f x = x) ∧
    -- for the complex numbers it is different: `a + bi` can be exchanged with `a - bi`
    ∃ g : ℂ → ℂ, (∀ a b : ℝ, g ⟨a, b⟩ = ⟨a, -b⟩) ∧ (∀ x y, g (x + y) = g x + g y) ∧
      (∀ x y, g (x * y) = g x * g y) ∧ (¬ ∀ x, g x = 0) ∧ ¬ ∀ x, g x = x := by
  constructor
  · intro f add mul ne
    have zero : f 0 = 0 := by simpa using add 0 0
    have one : f 1 = 1 := by
      have h := mul 1 1
      rw [mul_one] at h
      refine (mul_eq_left₀ fun h0 => ne fun x => ?_).1 h.symm
      rw [← mul_one x, mul, h0, mul_zero]
    let φ : ℝ →+* ℝ :=
      { toFun := f, map_one' := one, map_mul' := mul, map_zero' := zero, map_add' := add }
    have rat : ∀ r : ℚ, f r = r := fun r => map_ratCast φ r
    have sub : ∀ x y, f (x - y) = f x - f y := map_sub φ
    have nonneg : ∀ y, 0 ≤ y → 0 ≤ f y := by
      intro y hy
      rw [← Real.mul_self_sqrt hy, mul]
      exact mul_self_nonneg _
    intro x
    apply le_antisymm
    · by_contra! lt
      obtain ⟨r, h1, h2⟩ := exists_rat_btwn lt
      have := nonneg (r - x) (by linarith)
      rw [sub, rat] at this
      linarith
    · by_contra! lt
      obtain ⟨r, h1, h2⟩ := exists_rat_btwn lt
      have := nonneg (x - r) (by linarith)
      rw [sub, rat] at this
      linarith
  · refine ⟨starRingEnd ℂ, fun a b => rfl, map_add _, map_mul _, fun h => ?_, fun h => ?_⟩
    · simpa using h 1
    · have := congrArg Complex.im (h Complex.I)
      norm_num at this

end Arche.Developments.SixPromises.Claim15
