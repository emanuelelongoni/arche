import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevNtWholeGaussianTableWhenIIsAdmitted1.Orbits

private abbrev AllPairs (n : ℕ) := {v : ℤ × ℤ // v.1^2 + v.2^2 = (n:ℤ)}
private abbrev Quadrant (n : ℕ) := {v : ℤ × ℤ // v.1 ≥ 0 ∧ v.2 ≥ 0 ∧ v.1^2 + v.2^2 = (n:ℤ)}
private abbrev Sector (n : ℕ) := {v : ℤ × ℤ // v.1 ≥ v.2 ∧ v.2 ≥ 0 ∧ v.1^2 + v.2^2 = (n:ℤ)}

private def signed (b : Bool) (x : ℤ) := if b then -x else x

private lemma square (b : Bool) (x : ℤ) : (signed b x)^2 = x^2 := by
  cases b <;> simp [signed]

private lemma restore (x : ℤ) : signed (decide (x < 0)) |x| = x := by
  by_cases hx : x < 0
  · simp [signed, hx, abs_of_neg hx]
  · simp [signed, hx, abs_of_nonneg (le_of_not_gt hx)]

variable (n : ℕ) (h : ∀ x y : ℤ, x ^ 2 + y ^ 2 = (n:ℤ) → x ≠ 0 ∧ y ≠ 0 ∧ |x| ≠ |y|)

include h in
private theorem signs : Nat.card (AllPairs n) = 4 * Nat.card (Quadrant n) := by
  let e : AllPairs n ≃ (Bool × Bool) × Quadrant n := {
    toFun := fun ⟨⟨x,y⟩, he⟩ =>
      ((decide (x < 0), decide (y < 0)), ⟨(|x|, |y|), abs_nonneg _, abs_nonneg _,
        by simpa only [sq_abs] using he⟩)
    invFun := fun ⟨⟨b,c⟩, ⟨⟨x,y⟩, _, _, he⟩⟩ =>
      ⟨(signed b x, signed c y), by simpa only [square] using he⟩
    left_inv := by
      rintro ⟨⟨x,y⟩, he⟩
      exact Subtype.ext (Prod.ext (restore x) (restore y))
    right_inv := by
      rintro ⟨⟨b,c⟩, ⟨⟨x,y⟩, hx, hy, he⟩⟩
      obtain ⟨nx, ny, _⟩ := h x y he
      have px : 0 < x := lt_of_le_of_ne hx nx.symm
      have py : 0 < y := lt_of_le_of_ne hy ny.symm
      cases b <;> cases c <;> simp [signed, abs_of_pos px, abs_of_pos py, px, py, not_lt.mpr hx, not_lt.mpr hy]
  }
  rw [Nat.card_congr e, Nat.card_prod]
  simp

include h in
private theorem order : Nat.card (Quadrant n) = 2 * Nat.card (Sector n) := by
  let e : Quadrant n ≃ Bool × Sector n := {
    toFun := fun ⟨⟨x,y⟩, hx, hy, he⟩ =>
      if hxy : x < y then (true, ⟨(y,x), hxy.le, hx, (add_comm _ _).trans he⟩)
      else (false, ⟨(x,y), le_of_not_gt hxy, hy, he⟩)
    invFun := fun ⟨b, ⟨⟨x,y⟩, hxy, hy, he⟩⟩ =>
      if b then ⟨(y,x), hy, le_trans hy hxy, (add_comm _ _).trans he⟩
      else ⟨(x,y), le_trans hy hxy, hy, he⟩
    left_inv := by
      rintro ⟨⟨x,y⟩, hx, hy, he⟩
      by_cases hxy : x < y <;> simp [hxy]
    right_inv := by
      rintro ⟨b, ⟨⟨x,y⟩, hxy, hy, he⟩⟩
      have ne : y ≠ x := fun e => (h x y he).2.2 (congrArg (fun z : ℤ => |z|) e.symm)
      have p := lt_of_le_of_ne hxy ne
      cases b <;> simp [p, not_lt.mpr hxy]
  }
  rw [Nat.card_congr e, Nat.card_prod]
  simp

include h in
theorem eight :
    Nat.card {v : ℤ × ℤ // v.1^2 + v.2^2 = (n:ℤ)} =
      8 * Nat.card {v : ℤ × ℤ // v.1 ≥ v.2 ∧ v.2 ≥ 0 ∧ v.1^2 + v.2^2 = (n:ℤ)} := by
  exact (signs n h).trans (by rw [order n h, ← mul_assoc]; rfl)

end Arche.Lessons.Astra.ClaimsDevNtWholeGaussianTableWhenIIsAdmitted1.Orbits
