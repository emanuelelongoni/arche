import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevGeoEightBoundCountedTwice1.Tent

open scoped Real ComplexConjugate
open Complex

noncomputable section

def s (k : ℤ) : ℝ := if k = 0 then 1 else Real.sin (π*k/6) / (π*k/6)

def term (x : ℝ) (k : ℤ) : ℂ :=
  1/6 * (s k : ℂ)^2 * cexp (2 * π * I * k * x / 6)

private def wave (x : ℝ) (k : ℤ) : ℂ := cexp (2 * π * I * k * x / 6)

private def base (x : ℝ) (k : ℤ) : ℂ := 1 / (k:ℂ)^2 * wave x k

private def B (x : ℝ) : ℝ := x^2/36 - |x|/6 + 1/6

/-- The periodic second Bernoulli polynomial gives the series with coefficients 1/k². -/
private theorem series (x : ℝ) (hx : |x| ≤ 6) :
    HasSum (base x) (2 * (π:ℂ)^2 * B x) := by
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  have rep : ∃ t ∈ Set.Icc (0:ℝ) 1,
      (t : AddCircle (1:ℝ)) = ↑(x/6) ∧ bernoulliFun 2 t = B x := by
    rcases le_total 0 x with h|h
    · refine ⟨x/6, ⟨by linarith, by linarith⟩, rfl, ?_⟩
      rw [bernoulliFun_two, B, abs_of_nonneg h]
      ring
    · refine ⟨x/6+1, ⟨by linarith, by linarith⟩, AddCircle.coe_add_period 1 _, ?_⟩
      rw [bernoulliFun_two, B, abs_of_nonpos h]
      ring
  obtain ⟨t, ht, h, e⟩ := rep
  have hb := hasSum_one_div_pow_mul_fourier_mul_bernoulliFun (by decide : 2 ≤ 2) ht
  simp only [h, e, AddCircle.fourier_coe_apply, ofReal_one, div_one, ofReal_div,
    ofReal_ofNat] at hb
  have c : -(2 * (π:ℂ) * I)^2 / (↑(Nat.factorial 2) : ℂ) = 2 * (π:ℂ)^2 := by
    norm_num [Nat.factorial, mul_pow, I_sq]
    ring
  rw [c] at hb
  apply hb.congr_fun
  intro k
  unfold base wave
  congr 2
  ring

private theorem trig (u : ℂ) :
    2 - cexp (2*u*I) - cexp (-(2*u)*I) = 4 * sin u ^ 2 := by
  have h := cos_two_mul u
  rw [cos] at h
  rw [sin_sq]
  linear_combination -2 * h

private theorem change_wave (x : ℝ) (k : ℤ) :
    2 * wave x k - wave (x+1) k - wave (x-1) k =
      4 * sin (π*(k:ℂ)/6)^2 * wave x k := by
  let u := (π:ℂ) * k / 6
  have plus : wave (x+1) k = cexp (2*u*I) * wave x k := by
    unfold wave u
    rw [← exp_add, ofReal_add, ofReal_one]
    congr 1
    ring
  have minus : wave (x-1) k = cexp (-(2*u)*I) * wave x k := by
    unfold wave u
    rw [← exp_add, ofReal_sub, ofReal_one]
    congr 1
    ring
  rw [plus, minus, ← sub_mul, ← sub_mul, trig]

private theorem change_term (x : ℝ) (k : ℤ) :
    term x k = (if k = 0 then 1/6 else 0) +
      (3/(2*(π:ℂ)^2)) * (2 * base x k - base (x+1) k - base (x-1) k) := by
  by_cases hk : k = 0
  · simp [hk, term, s, base]
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  have hp : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  change 1/6 * (s k : ℂ)^2 * wave x k = _
  rw [ite_eq_right hk, zero_add, base, base, base, mul_left_comm (2:ℂ), ← mul_sub, ← mul_sub,
    change_wave, s, ite_eq_right hk, ofReal_div, ofReal_sin, ofReal_div, ofReal_mul,
    ofReal_intCast, ofReal_ofNat]
  field_simp
  ring

private theorem change_value (x : ℝ) :
    max 0 (1 - |x|) = 1/6 + 3 * (2 * B x - B (x+1) - B (x-1)) := by
  unfold B
  by_cases h : 0 ≤ x
  · rw [abs_of_nonneg h, abs_of_nonneg (show 0 ≤ x + 1 by linarith)]
    rcases le_total x 1 with e | e
    · rw [abs_of_nonpos (sub_nonpos.mpr e), max_eq_right (sub_nonneg.mpr e)]
      ring
    · rw [abs_of_nonneg (sub_nonneg.mpr e), max_eq_left (sub_nonpos.mpr e)]
      ring
  · rw [abs_of_neg (not_le.mp h), abs_of_nonpos (show x-1 ≤ 0 by linarith)]
    rcases le_total x (-1) with e | e
    · rw [abs_of_nonpos (show x+1 ≤ 0 by linarith), max_eq_left (by linarith)]
      ring
    · rw [abs_of_nonneg (show 0 ≤ x+1 by linarith), max_eq_right (by linarith)]
      ring

/-- Take the second difference at x, x+1, x-1, and restore the constant mode. -/
theorem tent_sum (x : ℝ) (hx : |x| ≤ 3) : HasSum (term x) (↑(max 0 (1 - |x|)) : ℂ) := by
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  have h := series x (by linarith)
  have plus := series (x+1) (abs_le.mpr ⟨by linarith, by linarith⟩)
  have minus := series (x-1) (abs_le.mpr ⟨by linarith, by linarith⟩)
  have hs := (hasSum_ite_eq (0:ℤ) (1/6:ℂ)).add
    ((((h.mul_left 2).sub plus).sub minus).mul_left (3/(2*(π:ℂ)^2)))
  have hp : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have value : (↑(max 0 (1 - |x|)) : ℂ) =
      1/6 + (3/(2*(π:ℂ)^2)) * (2 * (2 * (π:ℂ)^2 * B x) -
        2 * (π:ℂ)^2 * B (x+1) - 2 * (π:ℂ)^2 * B (x-1)) := by
    rw [change_value]
    push_cast
    field_simp
  rw [value]
  exact hs.congr_fun (change_term x)

theorem pairs {N : ℕ} (y : ℝ) (p : Fin N → ℝ) :
    (∑ j, ∑ l, cexp (2 * π * I * y * ↑(p j - p l))) =
      (↑(‖∑ j, cexp (2 * π * I * y * p j)‖ ^ 2) : ℂ) := by
  rw [← normSq_eq_norm_sq, ← mul_conj, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← exp_conj, ← exp_add, ofReal_sub]
  simp only [map_mul, map_ofNat, conj_ofReal, conj_I]
  congr 1
  ring

theorem m2 :
    (∀ x : ℝ, |x| ≤ 3 → HasSum (term x) (↑(max 0 (1 - |x|)) : ℂ) ∧
      Summable (fun k : ℤ => ‖term x k‖)) ∧
    ∀ (N : ℕ) (y : ℝ) (p : Fin N → ℝ),
      (∑ j, ∑ l, cexp (2 * π * I * y * ↑(p j - p l))) =
        (↑(‖∑ j, cexp (2 * π * I * y * p j)‖ ^ 2) : ℂ) :=
  ⟨fun x hx => ⟨tent_sum x hx, (tent_sum x hx).summable.norm⟩, fun _ => pairs⟩

end
end Arche.Lessons.Astra.ClaimsDevGeoEightBoundCountedTwice1.Tent
