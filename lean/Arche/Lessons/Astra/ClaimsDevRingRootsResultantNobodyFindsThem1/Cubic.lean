import Arche.Developments.HaveWeFoundAll.Claim1

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevRingRootsResultantNobodyFindsThem1.Cubic

open Polynomial

theorem fifth {A : Type*} [CommRing A] (x : A) (hx : x ^ 3 = x + 1) :
    x ^ 5 = x ^ 4 + 1 := by
  linear_combination (x ^ 2 - x + 1) * hx

/-- Splitting off the real root leaves a quadratic with negative discriminant. -/
theorem otherRoots (r : ℝ) (hr : r ^ 3 = r + 1) (lo : 1.3247 < r) :
    ∃ a b : ℂ, a ≠ b ∧ ∀ z : ℂ, (z ^ 3 = z + 1 ∧ z.im ≠ 0) ↔ z = a ∨ z = b := by
  have pos : 0 < 3 * r ^ 2 - 4 := by nlinarith
  let d := Real.sqrt (3 * r ^ 2 - 4)
  have hd : 0 < d := Real.sqrt_pos.2 pos
  let a := (-(r : ℂ) + d * Complex.I) * ((1 / 2 : ℝ) : ℂ)
  let b := (-(r : ℂ) - d * Complex.I) * ((1 / 2 : ℝ) : ℂ)
  have ha : a.im = d / 2 := by simp [a]; ring
  have hb : b.im = -d / 2 := by simp [b]; ring
  have root : (r : ℂ) ^ 3 = r + 1 := by exact_mod_cast hr
  have d2 : (d : ℂ) ^ 2 = 3 * (r : ℂ) ^ 2 - 4 := by
    exact_mod_cast (show d ^ 2 = 3 * r ^ 2 - 4 from Real.sq_sqrt pos.le)
  have t : ((d : ℂ) * Complex.I) ^ 2 = 4 - 3 * (r : ℂ) ^ 2 := by
    rw [mul_pow, Complex.I_sq, d2]
    ring
  refine ⟨a, b, fun h => ?_, fun z => ?_⟩
  · linarith [congrArg Complex.im h]
  have fac : z ^ 3 - z - 1 = (z - (r : ℂ)) * (z - a) * (z - b) := by
    unfold a b
    push_cast
    linear_combination root + ((z - (r : ℂ)) / 4) * t
  have roots : z ^ 3 = z + 1 ↔ z = r ∨ z = a ∨ z = b := by
    rw [← sub_eq_zero, ← sub_sub, fac, mul_eq_zero, mul_eq_zero, sub_eq_zero,
      sub_eq_zero, sub_eq_zero, or_assoc]
  rw [roots]
  constructor
  · rintro ⟨h | h, hn⟩
    · exact (hn (by rw [h, Complex.ofReal_im])).elim
    · exact h
  · rintro (rfl | rfl)
    · exact ⟨Or.inr (Or.inl rfl), by linarith⟩
    · exact ⟨Or.inr (Or.inr rfl), by linarith⟩

/-- The opening of "Nobody finds them". -/
theorem certificate :
    (∃! r : ℝ, r ^ 3 = r + 1) ∧
    (∀ r : ℝ, r ^ 3 = r + 1 → 1.3247 < r ∧ r < 1.32472 ∧ r ^ 5 = r ^ 4 + 1) ∧
    (∀ (A : Type*) [CommRing A], (X ^ 5 - X ^ 4 - 1 : A[X]) =
      (X ^ 2 - X + 1) * (X ^ 3 - X - 1)) ∧
    Irreducible (X ^ 3 - X - 1 : ℚ[X]) ∧
    (∃ a b : ℂ, a ≠ b ∧ ∀ z : ℂ, (z ^ 3 = z + 1 ∧ z.im ≠ 0) ↔ z = a ∨ z = b) ∧
    (∀ z : ℂ, z ^ 3 = z + 1 → z ^ 5 = z ^ 4 + 1) := by
  have h := Arche.Developments.HaveWeFoundAll.Claim1.certificate
  refine ⟨h.1, fun r hr => ?_, fun A _ => by ring, h.2.2.1, ?_, fifth⟩
  · have lo := (h.2.1 r hr).1
    refine ⟨lo, ?_, fifth r hr⟩
    by_contra! hle
    nlinarith [mul_nonneg (sub_nonneg.mpr hle)
      (by nlinarith : 0 ≤ r ^ 2 + 1.32472 * r + 1.32472 ^ 2 - 1)]
  · obtain ⟨r, hr, -⟩ := h.1
    exact otherRoots r hr (h.2.1 r hr).1

end Arche.Lessons.Astra.ClaimsDevRingRootsResultantNobodyFindsThem1.Cubic
