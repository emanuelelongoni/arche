import Arche.Lessons.EllipticCurves.Hasse

namespace Arche.Lessons.EllipticCurves.NoOtherPoint
open Hasse

/-- Step 1. For `q ≥ 5` there is a solution. -/
lemma five {F : Type*} [Field F] [Fintype F] (odd : Odd (Fintype.card F))
    (big : 5 ≤ Fintype.card F) {a b : F} (disc : 4*a^3+27*b^2 ≠ 0) :
    ∃ x y : F, y^2 = x^3+a*x+b := by
  have h := (abs_le.mp (hasse odd disc)).1
  generalize Fintype.card F = q at big h
  have big' : (5:ℝ) ≤ q := by exact_mod_cast big
  have sq : √(q:ℝ)^2 = q := Real.sq_sqrt (Nat.cast_nonneg q)
  have low : (√(q:ℝ)-1)^2 ≤ count a b := by
    calc (√(q:ℝ)-1)^2 = q+1-2*√q := by linear_combination sq
      _ ≤ count a b := by linarith
  have mono : √(5:ℝ) ≤ √q := Real.sqrt_le_sqrt big'
  have r5 : (2:ℝ) < √5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have step : (√(5:ℝ)-1)^2 ≤ (√(q:ℝ)-1)^2 := by
    apply pow_le_pow_left₀ <;> linarith
  have one : (1:ℝ) < (√(5:ℝ)-1)^2 := by nlinarith
  have more : 1 < count a b := by exact_mod_cast one.trans_le (step.trans low)
  -- So there is a point different from `O`.
  unfold count at more
  have pos : 0 < Nat.card {P : F × F // P.2^2 = P.1^3+a*P.1+b} := by omega
  obtain ⟨⟨⟨x,y⟩,h⟩⟩ := (Nat.card_pos_iff.mp pos).1
  exact ⟨x,y,h⟩

/-- Step 2. Over a field with three elements `y² = x³-x-1` has no solution. -/
lemma three {F : Type*} [Field F] [Fintype F] (h3 : Fintype.card F = 3) :
    4*(-1:F)^3+27*(-1)^2 ≠ 0 ∧ ∀ x y : F, y^2 ≠ x^3+(-1)*x+(-1) := by
  have z : (3:F) = 0 := by
    have := Nat.cast_card_eq_zero F
    rw [h3] at this
    exact_mod_cast this
  refine ⟨?_,fun x y e => ?_⟩
  · -- the value is `-4 = -1`
    have : 4*(-1:F)^3+27*(-1)^2 = -1 := by linear_combination 8*z
    rw [this]
    exact neg_ne_zero.mpr one_ne_zero
  · -- `x³ = x`, so the right side is `-1`, which is not a square
    have cube (u : F) : u^3 = u := by rw [← h3]; exact FiniteField.pow_card u
    have e' : y^2 = -1 := by rw [e,cube]; ring
    have c := cube y
    have : y = 0 := by
      have : y^3 = -y := by rw [pow_succ,e']; ring
      have : y+y = 0 := by linear_combination this-c
      linear_combination y*z-this
    rw [this] at e'
    exact one_ne_zero (by linear_combination e' : (1:F) = 0)

/-- x.nt.elliptic.no-other-point.solution. An elliptic curve without a point except `O`
exists over a field with `q` elements, `q` odd, only for `q = 3`, and for `q = 3` it does. -/
theorem noOtherPoint {F : Type*} [Field F] [Fintype F] (odd : Odd (Fintype.card F)) :
    (∃ a b : F, 4*a^3+27*b^2 ≠ 0 ∧ ¬ ∃ x y : F, y^2 = x^3+a*x+b) ↔ Fintype.card F = 3 := by
  constructor
  · rintro ⟨a,b,disc,none⟩
    by_contra ne
    have := Fintype.one_lt_card (α := F)
    obtain ⟨k,hk⟩ := odd
    exact none (five ⟨k,hk⟩ (by omega) disc)
  · intro h3
    obtain ⟨disc,none⟩ := three h3
    exact ⟨-1,-1,disc,fun ⟨x,y,e⟩ => none x y e⟩

end Arche.Lessons.EllipticCurves.NoOtherPoint
