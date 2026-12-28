import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevGeoEightPathsFourWaysToI1.Algebra

open scoped UpperHalfPlane

noncomputable section

def plus (z : ℍ) : ℍ := ⟨(z : ℂ) + 1, by simpa using z.im_pos⟩
def minus (z : ℍ) : ℍ := ⟨(z : ℂ) - 1, by simpa using z.im_pos⟩
def flip (z : ℍ) : ℍ := ⟨-1 / (z : ℂ), by
  simpa [Complex.div_im] using div_neg_of_neg_of_pos (neg_neg_of_pos z.im_pos) z.normSq_pos⟩

private lemma plus_minus (z : ℍ) : plus (minus z) = z :=
  UpperHalfPlane.ext (sub_add_cancel _ _)

private lemma minus_plus (z : ℍ) : minus (plus z) = z :=
  UpperHalfPlane.ext (add_sub_cancel_right _ _)

private lemma flip_flip (z : ℍ) : flip (flip z) = z := by
  apply UpperHalfPlane.ext
  change -1 / (-1 / (z : ℂ)) = (z : ℂ)
  field_simp [z.ne_zero]

private lemma side (w : ℍ) : flip (plus (flip w)) = minus (flip (minus w)) := by
  apply UpperHalfPlane.ext
  have hn : (w : ℂ) - 1 ≠ 0 := (minus w).ne_zero
  have h : -1 / (w : ℂ) + 1 = ((w : ℂ) - 1) / w := by
    field_simp [w.ne_zero]
    ring
  change -1 / (-1 / (w : ℂ) + 1) = -1 / ((w : ℂ) - 1) - 1
  rw [h]
  field_simp [w.ne_zero, hn]
  ring

/-- Both middle-ray identities and the equivalence for the two side paths.
Here `plus`, `minus` and `flip` send z to z + 1, z - 1 and -1/z respectively. -/
theorem m3 (e : ℂ) (he : e = 1 ∨ e = -1) (r P : ℍ → ℂ)
    (hP : ∀ z, P z = e * (z : ℂ)^2 * r (flip z)) :
    (∀ w : ℍ, (w : ℂ)^2 * P (flip w) = e * r w) ∧
    (∀ w : ℍ, (w : ℂ)^2 * r (flip w) = e * P w) ∧
    ((∀ w : ℍ, (w : ℂ)^2 * P (plus (flip w)) = e * P (minus w)) ↔
      ∀ z, r (plus z) = e * r z) := by
  have ee : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
  refine ⟨?_, ?_, ?_⟩
  · intro w
    rw [hP, flip_flip]
    change (w : ℂ)^2 * (e * (-1 / (w : ℂ))^2 * r w) = e * r w
    field_simp [w.ne_zero]
  · intro w
    rw [hP, ← mul_assoc, ← mul_assoc, ee, one_mul]
  have local_iff (w : ℍ) :
      (w : ℂ)^2 * P (plus (flip w)) = e * P (minus w) ↔
      r (flip (minus w)) = e * r (minus (flip (minus w))) := by
    have coeff : (w : ℂ)^2 * (plus (flip w) : ℂ)^2 = (minus w : ℂ)^2 := by
      change (w : ℂ)^2 * (-1 / (w : ℂ) + 1)^2 = ((w : ℂ) - 1)^2
      field_simp [w.ne_zero]
      ring
    rw [hP, hP, side]
    calc
      _ ↔ (minus w : ℂ)^2 * (e * r (minus (flip (minus w)))) =
          (minus w : ℂ)^2 * r (flip (minus w)) := by
        rw [← coeff]
        rcases he with rfl | rfl <;> ring_nf
      _ ↔ _ := by
        rw [mul_right_inj' (pow_ne_zero 2 (minus w).ne_zero), eq_comm]
  constructor
  · intro h z
    have eq := (local_iff (plus (flip (plus z)))).mp (h _)
    rwa [minus_plus, flip_flip, minus_plus] at eq
  · intro h w
    apply (local_iff w).mpr
    simpa only [plus_minus] using h (minus (flip (minus w)))

/-- The second difference of a quadratic with 1-periodic coefficients. -/
theorem m4 (r B C P : ℍ → ℂ)
    (hr : ∀ z, r (plus z) = r z) (hB : ∀ z, B (plus z) = B z)
    (hC : ∀ z, C (plus z) = C z)
    (hP : ∀ z, P z = (z : ℂ)^2 * r z + (z : ℂ) * B z + C z) (z : ℍ) :
    P (plus z) - 2 * P z + P (minus z) = 2 * r z := by
  have back (f : ℍ → ℂ) (hf : ∀ w, f (plus w) = f w) : f (minus z) = f z := by
    simpa only [plus_minus] using (hf (minus z)).symm
  rw [hP, hP, hP, hr, hB, hC, back r hr, back B hB, back C hC]
  simp only [plus, minus, UpperHalfPlane.coe_mk]
  ring

end

end Arche.Lessons.Astra.ClaimsDevGeoEightPathsFourWaysToI1.Algebra
