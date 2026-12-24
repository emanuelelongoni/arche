import Arche.Lessons.CircleInversion.Circles

/-! geo.inversion.false-centre.witness: inversion does not send centres to centres. -/

noncomputable section
namespace Arche.Lessons.CircleInversion.FalseCentre

open Complex OnePoint Shared Circles
open scoped ComplexConjugate

/-- The refuted claim for one circle of inversion and one circle `K` that does not pass through
`c`: the centre of `K` goes to the centre of the image. -/
def ClaimFor (c : ℂ) (r : ℝ) (a : ℂ) (s : ℝ) : Prop :=
  ∀ b t, 0 < t → inv c r '' circle a s = circle b t → inv c r a = b

/-- The refuted claim. -/
def Claim : Prop := ∀ c r a s, 0 < r → 0 < s → s ≠ ‖a - c‖ → ClaimFor c r a s

/-- Step 1: the example. -/
lemma example_image : inv 0 1 ((2 : ℂ) : Plane) = ((1 / 2 : ℂ) : Plane) ∧
    inv 0 1 '' circle 2 1 = circle (2 / 3) (1 / 3) ∧
    inv 0 1 ((3 : ℂ) : Plane) = ((1 / 3 : ℂ) : Plane) ∧
    inv 0 1 ((1 : ℂ) : Plane) = ((1 : ℂ) : Plane) ∧
    -- the segment from 1/3 to 1 is a diameter
    ((1 / 3 : ℂ) : Plane) ∈ circle (2 / 3) (1 / 3) ∧ ((1 : ℂ) : Plane) ∈ circle (2 / 3) (1 / 3) ∧
    ((1 / 3 : ℂ) + 1) / 2 = 2 / 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by norm_num⟩
  · rw [inv_coe 1 two_ne_zero, OnePoint.coe_eq_coe]; simp [map_ofNat]
  · rw [circle_image 0 2 one_pos one_pos (by norm_num)]
    congr 1
    · norm_num
    · norm_num
  · rw [inv_coe 1 three_ne_zero, OnePoint.coe_eq_coe]; simp [map_ofNat]
  · rw [inv_coe 1 one_ne_zero, OnePoint.coe_eq_coe]; simp
  · rw [mem_circle_coe]; norm_num
  · rw [mem_circle_coe]; norm_num

/-- The image of a point different from `c`, written with the vector from `c`. -/
lemma inv_vector {c a : ℂ} (r : ℝ) (h : a ≠ c) :
    inv c r a = ((c + ((r ^ 2 / ‖a - c‖ ^ 2 : ℝ) : ℂ) * (a - c) : ℂ) : Plane) := by
  rw [inv_coe r h, ← ofReal_pow, Touching.div_conj, normSq_eq_norm_sq]

/-- Step 2: the claim fails for every circle. -/
lemma never {c a : ℂ} {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (h : s ≠ ‖a - c‖) :
    ¬ClaimFor c r a s := by
  intro hc
  have hΔ : ‖a - c‖ ^ 2 - s ^ 2 ≠ 0 := by
    rw [sub_ne_zero]
    exact fun e => h ((pow_left_inj₀ hs.le (norm_nonneg _) two_ne_zero).mp e.symm)
  have := hc _ _ (by positivity) (circle_image c a hr hs h)
  by_cases hac : a = c
  · -- the centre goes to `∞`
    rw [hac, inv_centre] at this
    exact OnePoint.infty_ne_coe _ this
  · have hn : ‖a - c‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hac)
    rw [inv_vector r hac, OnePoint.coe_eq_coe, add_right_inj, mul_div_right_comm,
      mul_left_inj' (sub_ne_zero.mpr hac), ← ofReal_pow, ← ofReal_div, ofReal_inj,
      div_eq_div_iff (pow_ne_zero 2 hn) hΔ] at this
    have : r ^ 2 * s ^ 2 = 0 := by linarith
    exact absurd this (by positivity)

/-- What is true instead: the centre of the image is the image of `n`, where `n` is the image of
`c` under the inversion in `K`. -/
lemma instead {c a : ℂ} {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (h : s ≠ ‖a - c‖) {b : ℂ} {t : ℝ}
    (ht : 0 < t) (e : inv c r '' circle a s = circle b t) : inv c r (inv a s c) = b := by
  have hΔ : ‖a - c‖ ^ 2 - s ^ 2 ≠ 0 := by
    rw [sub_ne_zero]
    exact fun e => h ((pow_left_inj₀ hs.le (norm_nonneg _) two_ne_zero).mp e.symm)
  rw [circle_image c a hr hs h] at e
  obtain ⟨hb, -⟩ := circle_inj (by positivity) ht e
  rw [← hb]
  by_cases hac : a = c
  · rw [hac, inv_centre, inv_infty, sub_self]; simp
  · have hd : a - c ≠ 0 := sub_ne_zero.mpr hac
    have hn : ‖a - c‖ ≠ 0 := norm_ne_zero_iff.mpr hd
    set n : ℂ := a + ((s ^ 2 / ‖c - a‖ ^ 2 : ℝ) : ℂ) * (c - a) with hn'
    have e1 : inv a s c = (n : Plane) := inv_vector s (Ne.symm hac)
    have e2 : n - c = (((‖a - c‖ ^ 2 - s ^ 2) / ‖a - c‖ ^ 2 : ℝ) : ℂ) * (a - c) := by
      have : (((‖a - c‖ ^ 2 - s ^ 2) / ‖a - c‖ ^ 2 : ℝ) : ℂ) =
          1 - ((s ^ 2 / ‖a - c‖ ^ 2 : ℝ) : ℂ) := by
        rw [sub_div, div_self (pow_ne_zero 2 hn)]; push_cast; ring
      rw [this, hn', norm_sub_rev c a]; ring
    have hq : (‖a - c‖ ^ 2 - s ^ 2) / ‖a - c‖ ^ 2 ≠ 0 := div_ne_zero hΔ (pow_ne_zero 2 hn)
    have hnc : n ≠ c := by
      rw [← sub_ne_zero, e2]; exact mul_ne_zero (ofReal_ne_zero.mpr hq) hd
    rw [e1, inv_vector r hnc, OnePoint.coe_eq_coe, add_right_inj, e2, norm_mul, norm_real,
      mul_pow, Real.norm_eq_abs, sq_abs, ← mul_assoc, ← ofReal_mul, mul_div_right_comm, ← ofReal_pow,
      ← ofReal_div]
    congr 2
    field_simp

/-- geo.inversion.false-centre.witness. -/
theorem falseCentre : ¬Claim ∧
    (inv 0 1 ((2 : ℂ) : Plane) = ((1 / 2 : ℂ) : Plane) ∧
      inv 0 1 '' circle 2 1 = circle (2 / 3) (1 / 3) ∧
      inv 0 1 ((3 : ℂ) : Plane) = ((1 / 3 : ℂ) : Plane) ∧
      inv 0 1 ((1 : ℂ) : Plane) = ((1 : ℂ) : Plane) ∧
      ((1 / 3 : ℂ) : Plane) ∈ circle (2 / 3) (1 / 3) ∧
      ((1 : ℂ) : Plane) ∈ circle (2 / 3) (1 / 3) ∧ ((1 / 3 : ℂ) + 1) / 2 = 2 / 3) ∧
    ∀ c r a s, 0 < r → 0 < s → s ≠ ‖a - c‖ → ¬ClaimFor c r a s ∧
      ∀ b t, 0 < t → inv c r '' circle a s = circle b t → inv c r (inv a s c) = b := by
  refine ⟨fun h => ?_, example_image, fun c r a s hr hs h =>
    ⟨never hr hs h, fun b t ht e => instead hr hs h ht e⟩⟩
  -- the circle with centre 2 and radius 1
  have := h 0 1 2 1 one_pos one_pos (by norm_num) (2 / 3) (1 / 3) (by norm_num) example_image.2.1
  rw [example_image.1, OnePoint.coe_eq_coe] at this
  norm_num at this

end Arche.Lessons.CircleInversion.FalseCentre
end
