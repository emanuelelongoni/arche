import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.IsSquare

set_option autoImplicit false

namespace Arche.Developments.RoomToDivide.Claim2

/-!
Certificate for the claim `m2` of `dev.fld.extensions.finite-domain.room-to-divide`, stated in the
section "What the rational numbers see".
-/

/-- The numbers `a + b r` with rational `a` and `b`, as a space over the rational numbers. For
`r = √2` and `r = √3` these are the sets `ℚ(√2)` and `ℚ(√3)` of the reading. -/
def numbers (r : ℝ) : Submodule ℚ ℝ where
  carrier := {x | ∃ a b : ℚ, x = a + b * r}
  add_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨a', b', rfl⟩
    exact ⟨a + a', b + b', by push_cast; ring⟩
  zero_mem' := ⟨0, 0, by simp⟩
  smul_mem' := by
    rintro c _ ⟨a, b, rfl⟩
    exact ⟨c * a, c * b, by rw [Rat.smul_def]; push_cast; ring⟩

/-- If `r` is irrational, a number has only one description `a + b r`. -/
theorem unique {r : ℝ} (hr : Irrational r) {a b a' b' : ℚ}
    (h : (a : ℝ) + b * r = a' + b' * r) : a = a' ∧ b = b' := by
  have hb : b = b' := by
    by_contra hne
    have : (b : ℝ) - b' ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
    refine hr ⟨(a' - a) / (b - b'), ?_⟩
    push_cast
    rw [div_eq_iff this]
    linear_combination -h
  subst hb
  exact ⟨by exact_mod_cast add_right_cancel h, rfl⟩

/-- The two coordinates describe the elements of `numbers r` without repetition. -/
noncomputable def coordinates {r : ℝ} (hr : Irrational r) : (ℚ × ℚ) ≃ₗ[ℚ] numbers r :=
  LinearEquiv.ofBijective
    { toFun := fun p : ℚ × ℚ => (⟨p.1 + p.2 * r, p.1, p.2, rfl⟩ : numbers r)
      map_add' := fun p q => Subtype.ext (by simp; ring)
      map_smul' := fun c p => Subtype.ext (by simp [Rat.smul_def]; ring) }
    ⟨fun _ _ h => Prod.ext_iff.mpr (unique hr (congrArg Subtype.val h)),
      fun ⟨_, a, b, h⟩ => ⟨(a, b), Subtype.ext h.symm⟩⟩

/-- The claim `m2`. -/
theorem certificate :
    -- there is a map with `a + b√2 ↦ a + b√3` for all rational `a, b` (so it is well defined);
    -- it is a bijection and respects sums and rational multiples
    (∃ f : numbers √2 → numbers √3,
      (∀ (a b : ℚ) (x : numbers √2), (x : ℝ) = a + b * √2 → (f x : ℝ) = a + b * √3) ∧
      Function.Bijective f ∧
      (∀ x y, f (x + y) = f x + f y) ∧ ∀ (c : ℚ) x, f (c • x) = c • f x) ∧
    -- some `a + b√2` has the square 2
    (∃ a b : ℚ, ((a : ℝ) + b * √2) ^ 2 = 2) ∧
    -- no `a + b√3` has the square 2
    ¬ ∃ a b : ℚ, ((a : ℝ) + b * √3) ^ 2 = 2 := by
  have i2 : Irrational √2 := irrational_sqrt_two
  have i3 : Irrational √3 := by simpa using Nat.prime_three.irrational_sqrt
  refine ⟨?_, ⟨0, 1, by simp⟩, ?_⟩
  · let f := (coordinates i2).symm.trans (coordinates i3)
    refine ⟨f, fun a b x hx => ?_, f.bijective, map_add f, map_smul f⟩
    have : x = coordinates i2 (a, b) := Subtype.ext hx
    rw [this, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    rfl
  · rintro ⟨a, b, h⟩
    have sq3 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h' : ((a ^ 2 + 3 * b ^ 2 : ℚ) : ℝ) + (2 * (a * b) : ℚ) * √3 = (2 : ℚ) + (0 : ℚ) * √3 := by
      push_cast
      linear_combination h - (b : ℝ) ^ 2 * sq3
    obtain ⟨h1, h2⟩ := unique i3 h'
    rcases mul_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left two_ne_zero) with rfl | rfl
    · have no6 : ¬ IsSquare (6 : ℚ) := by norm_num
      exact no6 ⟨3 * b, by linear_combination -3 * h1⟩
    · have no2 : ¬ IsSquare (2 : ℚ) := by norm_num
      exact no2 ⟨a, by linear_combination -h1⟩

end Arche.Developments.RoomToDivide.Claim2
