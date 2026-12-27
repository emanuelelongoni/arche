import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLinFormsFiniteCircleOnAClock1.Lines

/-- Every admissible slope gives a second point, and each second point
determines its slope uniquely. -/
theorem certificate {K : Type*} [Field K] [Finite K] (hs : Odd (Nat.card K)) :
    (∀ m : K, 1 + m^2 ≠ 0 →
      let t := 2 / (1 + m^2)
      (-1 + t)^2 + (m * t)^2 = 1 ∧ (-1 + t, m * t) ≠ (-1, 0)) ∧
    (∀ x y : K, x^2 + y^2 = 1 → (x, y) ≠ (-1, 0) →
      ∃! m : K, 1 + m^2 ≠ 0 ∧
        (x, y) = (-1 + 2 / (1 + m^2), m * (2 / (1 + m^2)))) := by
  let := Fintype.ofFinite K
  have hchar : ringChar K ≠ 2 := by
    rw [Nat.card_eq_fintype_card, Nat.odd_iff] at hs
    intro h
    exact one_ne_zero (hs.symm.trans (FiniteField.even_card_of_char_two h))
  have h2 : (2 : K) ≠ 0 := by
    intro h
    apply Ring.neg_one_ne_one_of_char_ne_two hchar
    linear_combination -h
  constructor
  · intro m hm
    let t : K := 2 / (1 + m^2)
    have ht : t * (1 + m^2) = 2 := div_mul_cancel₀ _ hm
    change (-1 + t)^2 + (m * t)^2 = 1 ∧ (-1 + t, m * t) ≠ (-1, 0)
    constructor
    · linear_combination t * ht
    · intro h
      have hx : -1 + t = -1 := congrArg Prod.fst h
      apply div_ne_zero h2 hm
      change t = 0
      linear_combination hx
  · intro x y hxy hp
    have hx : x + 1 ≠ 0 := by
      intro h
      apply hp
      have ex : x = -1 := by linear_combination h
      have ey : y ^ 2 = 0 := by rw [ex] at hxy; linear_combination hxy
      exact Prod.ext ex (sq_eq_zero_iff.mp ey)
    let m := y / (x + 1)
    have hy : m * (x + 1) = y := div_mul_cancel₀ _ hx
    have ht : (x + 1) * (1 + m^2) = 2 := by
      apply mul_left_cancel₀ hx
      linear_combination hxy + (m * (x + 1) + y) * hy
    have hm : 1 + m^2 ≠ 0 := fun h => h2 (by rw [← ht, h, mul_zero])
    refine ⟨m, ⟨hm, ?_⟩, ?_⟩
    · rw [← (eq_div_iff hm).mpr ht, hy, add_comm x, neg_add_cancel_left]
    · rintro u ⟨_, he⟩
      obtain ⟨ex, ey⟩ := Prod.mk.inj he
      apply (eq_div_iff hx).mpr
      linear_combination u * ex - ey

end Arche.Lessons.Astra.ClaimsDevLinFormsFiniteCircleOnAClock1.Lines
