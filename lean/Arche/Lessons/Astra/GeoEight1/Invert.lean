import Arche.Lessons.Astra.GeoEight1.Paths

set_option autoImplicit false
open Complex Set MeasureTheory
noncomputable section

namespace Arche.Lessons.Astra.GeoEight1.Invert
open Paths
variable {ε : ℂ} {ρ : ℂ → ℂ} {C : ℝ}

private lemma nz (z : ℂ) (hz : z ∈ H) : z ≠ 0 := by
  rintro rfl
  exact lt_irrefl (0 : ℝ) hz

private lemma stays (z : ℂ) (hz : z ∈ H) : invS z ∈ H := by
  change 0 < (invS z).im
  simpa [invS, Complex.div_im, neg_div] using
    (div_pos (show 0 < z.im from hz) (Complex.normSq_pos.mpr (nz z hz)))

private lemma shift (d : Data ε ρ C) (b : ℝ) (hb : b = -1 ∨ b = 1)
    (w : ℂ) (hw : w ∈ H) : ρ (w-b) = ε * ρ w := by
  rcases hb with rfl | rfl
  · simpa using d.per w hw
  have h := d.per (w-1) (by simpa [H] using hw)
  rw [sub_add_cancel] at h
  rw [ofReal_one, h]
  rcases d.sign with rfl | rfl <;> ring

theorem flip (d : Data ε ρ C) (b : ℝ) (hb : b = -1 ∨ b = 1) (z : ℂ) (hz : z ∈ H) :
    Phi ε ρ (z-b) * (z^4)⁻¹ = ε * (z^2)⁻¹ * Phi ε ρ (invS z - (-b)) := by
  have hn := nz z hz
  have hzb : z-b ∈ H := by simpa [H] using hz
  have hne := nz _ hzb
  have he : invS z - (↑(-b) : ℂ) = b * (z-b) / z := by
    rcases hb with rfl | rfl <;> simp only [invS, ofReal_neg, ofReal_one] <;> field_simp <;> ring
  have hi : invS (invS z - (↑(-b) : ℂ)) = invS (z-b) - b := by
    rw [he]
    unfold invS
    rcases hb with rfl | rfl <;> simp only [ofReal_neg, ofReal_one] at hne ⊢ <;> field_simp <;> ring
  simp only [ofReal_neg] at hi he
  unfold Phi
  rw [hi, shift d b hb _ (stays _ hzb), he, div_pow, mul_pow]
  have hb2 : (b : ℂ)^2 = 1 := by rcases hb with rfl | rfl <;> norm_num
  rw [hb2]
  rcases d.sign with rfl | rfl <;> ring

private lemma swap (S : Set ℝ) (hs : MeasurableSet S) (hp : ∀ t ∈ S, 0 < t)
    (g : ℝ → ℂ) :
    (∫ t in Inv.inv '' S, g t) = ∫ t in S, ((t : ℂ)^2)⁻¹ * g t⁻¹ := by
  have der : ∀ t ∈ S, HasDerivWithinAt (fun x : ℝ => x⁻¹) (-(t ^ 2)⁻¹) S t :=
    fun t ht => (hasDerivAt_inv (hp t ht).ne').hasDerivWithinAt
  rw [integral_image_eq_integral_abs_deriv_smul hs der inv_injective.injOn g]
  apply setIntegral_congr_fun hs
  intro t _
  simp [abs_of_nonneg (show 0 ≤ (t^2)⁻¹ by positivity), Complex.real_smul]

private lemma imageU : Inv.inv '' Ioo (0 : ℝ) 1 = T := by
  ext t
  constructor
  · rintro ⟨x, ⟨hx,hx'⟩, rfl⟩
    exact (one_lt_inv₀ hx).mpr hx'
  · intro ht
    have h : 1 < t := ht
    exact ⟨t⁻¹, ⟨inv_pos.mpr (zero_lt_one.trans h), inv_lt_one_of_one_lt₀ h⟩, inv_inv _⟩

private lemma imageT : Inv.inv '' T = Ioo (0 : ℝ) 1 := by
  rw [← imageU, image_image]
  simp

private lemma rInv (t : ℝ) : invS (ray t) = ray t⁻¹ := by
  simp [invS, ray, div_eq_mul_inv, mul_comm, Complex.inv_I]

private lemma rSq (t : ℝ) : (ray t)^2 = -(t : ℂ)^2 := by
  simp [ray, mul_pow]

private lemma rFour (t : ℝ) : (ray t)^4 = (t : ℂ)^4 := by
  rw [show 4 = 2*2 by rfl, pow_mul, rSq, neg_sq, ← pow_mul]

theorem axis (d : Data ε ρ C) (s : ℂ) :
    (∫ t in U, weight ε ρ 0 t * ((seg 0 t)^4)⁻¹ * ker s (invS (seg 0 t))) = -ε * last ρ s ∧
    (∫ t in T, tail ρ t * ((ray t)^4)⁻¹ * ker s (invS (ray t))) = -ε * piece ε ρ 0 s := by
  have seg0 (t : ℝ) : seg 0 t = ray t := by simp [seg, ray]
  constructor
  · have eq := swap (Ioo 0 1) measurableSet_Ioo (fun _ h => h.1)
      (fun t => tail ρ t * ker s (ray t))
    rw [imageU] at eq
    rw [U, integral_Ioc_eq_integral_Ioo, last, eq, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    have hn := Complex.ofReal_ne_zero.mpr ht.1.ne'
    simp only [weight, ofReal_zero, sub_zero, seg0, Phi, rSq, rInv, rFour, tail]
    field_simp
  · have eq := swap T measurableSet_Ioi (fun _ h => zero_lt_one.trans h)
      (fun t => weight ε ρ 0 t * ker s (seg 0 t))
    rw [imageT] at eq
    rw [piece, U, integral_Ioc_eq_integral_Ioo, eq, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    simp only [weight, ofReal_zero, sub_zero, seg0, Phi, rSq, rInv, rFour, tail,
      inv_inv, ofReal_inv, inv_pow]
    rcases d.sign with rfl | rfl <;> ring

end Arche.Lessons.Astra.GeoEight1.Invert
