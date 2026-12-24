import Arche.Lessons.BanachAlgebras.SpectrumRoots

/-!
The spectra of `ab` and `ba` differ at most by the number `0`, and `ab - ba = 1` is impossible.
-/

namespace Arche.Lessons.BanachAlgebras.Product

open Arche.Lessons.BanachAlgebras.Algebra

/-- The answer: if `c` is the inverse of `1 - ab`, then `1 + bca` is the inverse of `1 - ba`. -/
theorem other_inverse {R : Type*} [Ring R] {a b c : R}
    (h1 : (1 - a * b) * c = 1) (h2 : c * (1 - a * b) = 1) :
    (1 - b * a) * (1 + b * c * a) = 1 ∧ (1 + b * c * a) * (1 - b * a) = 1 := by
  constructor
  · calc (1 - b * a) * (1 + b * c * a)
        = 1 - b * a + b * c * a - b * a * b * c * a := by noncomm_ring
      _ = 1 - b * a + b * ((1 - a * b) * c) * a := by noncomm_ring
      _ = 1 := by rw [h1]; noncomm_ring
  · calc (1 + b * c * a) * (1 - b * a)
        = 1 - b * a + b * c * a - b * c * a * b * a := by noncomm_ring
      _ = 1 - b * a + b * (c * (1 - a * b)) * a := by noncomm_ring
      _ = 1 := by rw [h2]; noncomm_ring

theorem unit_swap {R : Type*} [Ring R] {a b : R} (h : IsUnit (1 - a * b)) :
    IsUnit (1 - b * a) := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨h1, h2⟩ := other_inverse (a := a) (b := b) (c := ↑u⁻¹)
    (by rw [← hu, Units.mul_inv]) (by rw [← hu, Units.inv_mul])
  exact ⟨⟨_, _, h1, h2⟩, rfl⟩

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

/-- For `l ≠ 0` the formula is applied to `a / l` and `b`. -/
theorem unit_swap_scaled (a b : A) {l : ℂ} (hl : l ≠ 0)
    (h : IsUnit (algebraMap ℂ A l - a * b)) : IsUnit (algebraMap ℂ A l - b * a) := by
  have h1 := SpectrumRoots.unit_scaled hl h
  rw [← smul_mul_assoc] at h1
  have h2 := unit_swap h1
  rw [mul_smul_comm] at h2
  have h3 : algebraMap ℂ A l - b * a = algebraMap ℂ A l * (1 - l⁻¹ • (b * a)) := by
    rw [mul_sub, mul_one, ← Algebra.smul_def, smul_smul, mul_inv_cancel₀ hl, one_smul]
  rw [h3]
  exact ((IsUnit.mk0 _ hl).map (algebraMap ℂ A)).mul h2

/-- Step 1. The spectra of `ab` and `ba` agree outside `0`. -/
theorem spectra (a b : A) : spectrum ℂ (a * b) \ {0} = spectrum ℂ (b * a) \ {0} := by
  ext l
  constructor
  · rintro ⟨h, hl⟩
    exact ⟨fun hu => h (unit_swap_scaled b a hl hu), hl⟩
  · rintro ⟨h, hl⟩
    exact ⟨fun hu => h (unit_swap_scaled a b hl hu), hl⟩

/-- Step 2. The spectrum of `1 + x` is the spectrum of `x` moved by `1`. -/
theorem shift (x : A) (l : ℂ) : l + 1 ∈ spectrum ℂ (1 + x) ↔ l ∈ spectrum ℂ x := by
  have h : algebraMap ℂ A (l + 1) - (1 + x) = algebraMap ℂ A l - x := by
    rw [map_add, map_one]; abel
  change ¬IsUnit (algebraMap ℂ A (l + 1) - (1 + x)) ↔ ¬IsUnit (algebraMap ℂ A l - x)
  rw [h]

variable [CompleteSpace A] [NormOneClass A]

/-- Step 2. `ab - ba = 1` is impossible. -/
theorem commutator (a b : A) : a * b - b * a ≠ 1 := by
  intro h
  have hab : a * b = 1 + b * a := sub_eq_iff_eq_add.1 h
  have hstep : ∀ l : ℂ, l + 1 ∈ spectrum ℂ (a * b) ↔ l ∈ spectrum ℂ (b * a) := by
    intro l; rw [hab]; exact shift _ l
  have hne := (SpectrumRoots.byRoots (b * a)).2.1
  have hc := spectrum_compact (b * a)
  obtain ⟨u, hu, hmax⟩ := hc.exists_isMaxOn hne Complex.continuous_re.continuousOn
  obtain ⟨v, hv, hmin⟩ := hc.exists_isMinOn hne Complex.continuous_re.continuousOn
  rcases le_or_gt 0 u.re with hM | hM
  · -- `M + 1 > 0` belongs to a nonzero number in both spectra.
    have h0 : u + 1 ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      simp at this
      linarith
    have hmem : u + 1 ∈ spectrum ℂ (b * a) \ {0} := by
      rw [← spectra a b]; exact ⟨(hstep u).2 hu, h0⟩
    have h1 : (u + 1).re ≤ u.re := hmax hmem.1
    simp at h1
    linarith
  · -- `m < 0` belongs to a nonzero number in both spectra.
    have hvu : v.re ≤ u.re := hmin hu
    have h0 : v ≠ 0 := by
      rintro rfl
      simp at hvu
      linarith
    have hmem : v ∈ spectrum ℂ (a * b) \ {0} := by
      rw [spectra a b]; exact ⟨hv, h0⟩
    have h2 : v - 1 ∈ spectrum ℂ (b * a) := by
      rw [← hstep, sub_add_cancel]; exact hmem.1
    have h3 : v.re ≤ (v - 1).re := hmin h2
    simp at h3
    linarith

/-- x.ana.banach-algebras.product.solution. The spectra of `ab` and `ba` differ at most by
the number `0`, and `ab - ba = 1` is impossible. -/
theorem product (a b : A) :
    spectrum ℂ (a * b) \ {0} = spectrum ℂ (b * a) \ {0} ∧ a * b - b * a ≠ 1 :=
  ⟨spectra a b, commutator a b⟩

end Arche.Lessons.BanachAlgebras.Product
