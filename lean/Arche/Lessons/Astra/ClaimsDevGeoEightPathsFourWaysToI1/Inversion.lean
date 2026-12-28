import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevGeoEightPathsFourWaysToI1.Inversion

open Complex Set
noncomputable section

def S (z : ℂ) : ℂ := -1 / z

def ray (a : ℝ) : Set ℂ := {z | 0 < z.im ∧ z.re = a}

def line (a : ℝ) : Set ℂ :=
  (fun t : ℝ => (1 - (t : ℂ)) * a + t * I) '' Ioc 0 1

/-- On the circle of diameter from a to i, take the upper part on a's side
of the imaginary axis. For a = ±1 this includes i and excludes a. -/
def arc (a : ℝ) : Set ℂ :=
  {z | 0 < z.im ∧ 0 ≤ a * z.re ∧ (z.re - a/2)^2 + (z.im - 1/2)^2 = 1/2}

private lemma twice (z : ℂ) : S (S z) = z := by simp [S]

private lemma mem (z : ℂ) (A : Set ℂ) : z ∈ S '' A ↔ S z ∈ A := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    rwa [twice]
  · exact fun hz => ⟨_, hz, twice z⟩

private lemma coords (z : ℂ) :
    (S z).re = -(z.re / normSq z) ∧ (S z).im = z.im / normSq z := by
  rw [S, neg_div, one_div, neg_re, neg_im, inv_re, inv_im, neg_div, neg_neg]; exact ⟨rfl, rfl⟩

private lemma pos (z : ℂ) : 0 < (S z).im ↔ 0 < z.im := by
  by_cases h : z = 0
  · simp [h, S]
  rw [(coords z).2, div_pos_iff_of_pos_right (normSq_pos.mpr h)]

private lemma nz (z : ℂ) (h : 0 < z.im) : z ≠ 0 := by
  rintro rfl
  simp at h

private lemma line_mem (z : ℂ) (a : ℝ) (ha : a^2 = 1) :
    z ∈ line a ↔ 0 < z.im ∧ 0 ≤ a * z.re ∧ a * z.re + z.im = 1 := by
  constructor
  · rintro ⟨t, ⟨ht, ht'⟩, rfl⟩
    simp only [add_im, mul_im, sub_re, one_re, ofReal_re, ofReal_im, sub_im, one_im,
      I_im, I_re, add_re, mul_re]
    have h : a * ((1-t)*a) = 1-t := by linear_combination (1-t) * ha
    constructor
    · linarith
    constructor <;> linarith
  · rintro ⟨hz, h, e⟩
    refine ⟨z.im, ⟨hz, by linarith⟩, ?_⟩
    apply Complex.ext <;> simp
    rw [show 1-z.im = a*z.re by linarith]
    linear_combination z.re * ha

private lemma line_image (a : ℝ) (ha : a^2 = 1) : S '' line a = arc (-a) := by
  ext z
  rw [mem, line_mem (S z) a ha, pos]
  change _ ↔ 0 < z.im ∧ _ ∧ _
  refine and_congr_right fun hz => ?_
  have h := normSq_pos.mpr (nz z hz)
  rw [(coords z).1, (coords z).2, mul_neg, ← neg_mul, ← mul_div_assoc,
    ← add_div, le_div_iff₀ h, zero_mul, div_eq_iff h.ne', one_mul, normSq_apply]
  refine and_congr_right fun _ => ?_
  constructor <;> intro e <;> linarith

private lemma fixed (z : ℂ) (hz : 0 < z.im) : S z = z ↔ z = I := by
  rw [S, div_eq_iff (nz z hz), ← sq, ← I_sq, eq_comm, sq_eq_sq_iff_eq_or_eq_neg]
  exact or_iff_left (by rintro rfl; norm_num at hz)

theorem m2 :
    S '' ray 0 = ray 0 ∧
    (∀ t : ℝ, 0 < t → S (t * I) = ((t⁻¹ : ℝ) : ℂ) * I) ∧
    StrictAntiOn (fun t : ℝ => t⁻¹) (Ioi 0) ∧
    S '' ray (-1) = {z : ℂ | 0 < z.im ∧ (z.re - 1/2)^2 + z.im^2 = 1/4} ∧
    (∀ z : ℂ, 0 < z.im → (S z = z ↔ z = I)) ∧
    S '' line (-1) = arc 1 ∧ S '' line 1 = arc (-1) := by
  refine ⟨?_, ?_, ?_, ?_, fixed, by simpa using line_image (-1) (by norm_num),
    line_image 1 (by norm_num)⟩
  · ext z
    rw [mem]
    simp only [ray, mem_ofPred_eq, pos]
    refine and_congr_right fun hz => ?_
    rw [(coords z).1, neg_eq_zero, div_eq_zero_iff, or_iff_left (normSq_pos.mpr (nz z hz)).ne']
  · intro t _
    have e : I⁻¹ = -I := (eq_inv_of_mul_eq_one_left (by rw [neg_mul, I_mul_I, neg_neg])).symm
    rw [S, neg_div, one_div, mul_inv, e, mul_neg, neg_neg, ofReal_inv]
  · intro x hx y _ hxy
    simpa only [one_div] using one_div_lt_one_div_of_lt (show 0 < x from hx) hxy
  · ext z
    rw [mem]
    simp only [ray, mem_ofPred_eq, pos]
    refine and_congr_right fun hz => ?_
    rw [(coords z).1, neg_inj, div_eq_iff (normSq_pos.mpr (nz z hz)).ne', normSq_apply]
    constructor <;> intro e <;> linarith

end
end Arche.Lessons.Astra.ClaimsDevGeoEightPathsFourWaysToI1.Inversion
