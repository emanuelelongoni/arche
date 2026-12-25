import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.OneFactorisation.Claim8

/-!
Certificate for the claim `m8` of `dev.nt.division.exponents.one-factorisation`, the sentence on
`√-5` in the section "What each of them uses".

`s` is a complex number with `s ^ 2 = -5`, either of the two.
-/

/-- `z` is one of the numbers `a + b s` with integers `a` and `b`. -/
def IsNumber (s z : ℂ) : Prop := ∃ a b : ℤ, z = a + b * s

/-- `z` is not a product of two such numbers unless one of these is `1` or `-1`. -/
def CannotBeSplit (s z : ℂ) : Prop :=
  ∀ x y : ℂ, IsNumber s x → IsNumber s y → z = x * y → (x = 1 ∨ x = -1) ∨ (y = 1 ∨ y = -1)

/-- `s` is not real, so `a` and `b` are determined by `a + b s`. -/
theorem coords {s : ℂ} (hs : s ^ 2 = -5) {a b c d : ℤ} (h : (a : ℂ) + b * s = c + d * s) :
    a = c ∧ b = d := by
  have h1 : ((a - c : ℤ) : ℂ) = ((d - b : ℤ) : ℂ) * s := by push_cast; linear_combination h
  have h2 : (a - c) ^ 2 + 5 * (d - b) ^ 2 = 0 := by
    have : (((a - c : ℤ) : ℂ)) ^ 2 + 5 * ((d - b : ℤ) : ℂ) ^ 2 = 0 := by
      rw [h1, mul_pow, hs]; ring
    exact_mod_cast this
  have h3 : a - c = 0 := by nlinarith [sq_nonneg (a - c), sq_nonneg (d - b)]
  have h4 : d - b = 0 := by nlinarith [sq_nonneg (a - c), sq_nonneg (d - b)]
  omega

/-- `a ^ 2 + 5 b ^ 2` is never 3 or 7. -/
theorem norm_ne (a b : ℤ) : a ^ 2 + 5 * b ^ 2 ≠ 3 ∧ a ^ 2 + 5 * b ^ 2 ≠ 7 := by
  have key : ∀ N : ℤ, N ≤ 7 → a ^ 2 + 5 * b ^ 2 = N → (-2 ≤ a ∧ a ≤ 2) ∧ (-1 ≤ b ∧ b ≤ 1) :=
    fun N hN h => ⟨⟨by nlinarith [sq_nonneg b], by nlinarith [sq_nonneg b]⟩,
      ⟨by nlinarith [sq_nonneg a], by nlinarith [sq_nonneg a]⟩⟩
  constructor <;> intro h <;> obtain ⟨⟨h1, h2⟩, h3, h4⟩ := key _ (by norm_num) h <;>
    interval_cases a <;> interval_cases b <;> omega

/-- `a ^ 2 + 5 b ^ 2 = 1` only for `1` and `-1`. -/
theorem norm_one {s : ℂ} {a b : ℤ} (h : a ^ 2 + 5 * b ^ 2 = 1) :
    (a : ℂ) + b * s = 1 ∨ (a : ℂ) + b * s = -1 := by
  have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
  subst hb
  rcases sq_eq_one_iff.mp (by linarith : a ^ 2 = 1) with rfl | rfl <;> simp

/-- If `e ^ 2 + 5 f ^ 2` is 9, 49 or 21, then `e + f s` cannot be split. -/
theorem cannot_be_split {s : ℂ} (hs : s ^ 2 = -5) (e f : ℤ)
    (h : e ^ 2 + 5 * f ^ 2 = 9 ∨ e ^ 2 + 5 * f ^ 2 = 49 ∨ e ^ 2 + 5 * f ^ 2 = 21) :
    CannotBeSplit s (e + f * s) := by
  rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩ hz
  obtain ⟨h1, h2⟩ := coords hs (a := e) (b := f) (c := a * c - 5 * b * d) (d := a * d + b * c) (by
    push_cast
    linear_combination hz + (b * d : ℂ) * hs)
  have hN : (a ^ 2 + 5 * b ^ 2) * (c ^ 2 + 5 * d ^ 2) = e ^ 2 + 5 * f ^ 2 := by rw [h1, h2]; ring
  have hx := norm_ne a b
  have hy := norm_ne c d
  have hx1 := norm_one (s := s) (a := a) (b := b)
  have hy1 := norm_one (s := s) (a := c) (b := d)
  have hx0 : 0 ≤ a ^ 2 + 5 * b ^ 2 := by positivity
  generalize a ^ 2 + 5 * b ^ 2 = X at *
  generalize c ^ 2 + 5 * d ^ 2 = Y at *
  suffices X = 1 ∨ Y = 1 from this.imp hx1 hy1
  -- a divisor of 9, 49 or 21 other than 3 and 7, whose quotient is not 3 or 7 either
  have hle : X ≤ 49 := by
    have hd : X ∣ e ^ 2 + 5 * f ^ 2 := ⟨Y, hN.symm⟩
    have := Int.le_of_dvd (by omega) hd
    omega
  rcases h with h | h | h <;> rw [h] at hN <;> interval_cases X <;> omega

/-- The claim `m8`, for each of the two square roots `s` of `-5`. -/
theorem certificate (s : ℂ) (hs : s ^ 2 = -5) :
    -- the four factors are numbers a + b s with integers a, b
    (IsNumber s 3 ∧ IsNumber s 7 ∧ IsNumber s (1 + 2 * s) ∧ IsNumber s (1 - 2 * s)) ∧
    -- 21 = 3 * 7 = (1 + 2 s)(1 - 2 s)
    ((21 : ℂ) = 3 * 7 ∧ (21 : ℂ) = (1 + 2 * s) * (1 - 2 * s)) ∧
    -- none of the four is a product of two such numbers unless one of these is 1 or -1
    (CannotBeSplit s 3 ∧ CannotBeSplit s 7 ∧ CannotBeSplit s (1 + 2 * s) ∧
      CannotBeSplit s (1 - 2 * s)) ∧
    -- 3 is not 1 or -1 times one of 1 + 2 s, 1 - 2 s
    (∀ e : ℂ, e = 1 ∨ e = -1 → 3 ≠ e * (1 + 2 * s) ∧ 3 ≠ e * (1 - 2 * s)) := by
  have split := @cannot_be_split s hs
  refine ⟨⟨⟨3, 0, by simp⟩, ⟨7, 0, by simp⟩, ⟨1, 2, by simp⟩, ⟨1, -2, by push_cast; ring⟩⟩,
    ⟨by norm_num, by linear_combination 4 * hs⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simpa using split 3 0 (by norm_num)
  · simpa using split 7 0 (by norm_num)
  · simpa using split 1 2 (by norm_num)
  · simpa [sub_eq_add_neg] using split 1 (-2) (by norm_num)
  · have no : ∀ c d : ℤ, d ≠ 0 → (3 : ℂ) ≠ c + d * s := fun c d hd h =>
      hd (coords hs (a := 3) (b := 0) (c := c) (d := d) (by simpa using h)).2.symm
    rintro e (rfl | rfl)
    · exact ⟨fun h => no 1 2 (by norm_num) (by push_cast; linear_combination h),
        fun h => no 1 (-2) (by norm_num) (by push_cast; linear_combination h)⟩
    · exact ⟨fun h => no (-1) (-2) (by norm_num) (by push_cast; linear_combination h),
        fun h => no (-1) 2 (by norm_num) (by push_cast; linear_combination h)⟩

end Arche.Developments.OneFactorisation.Claim8
