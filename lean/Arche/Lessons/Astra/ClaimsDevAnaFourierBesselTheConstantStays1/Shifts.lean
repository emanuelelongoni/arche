import Mathlib
noncomputable section
open scoped ComplexConjugate
namespace Arche.Lessons.Astra.ClaimsDevAnaFourierBesselTheConstantStays1.Shifts

def wave (n : ℤ) (x : ℝ) := Complex.exp (2 * Real.pi * Complex.I * n * x)

def coeff (f : ℝ → ℂ) (n : ℤ) : ℂ := ∫ x in (0 : ℝ)..1, f x * wave (-n) x

lemma wave_add (n : ℤ) (x a : ℝ) : wave n (x+a) = wave n x * wave n a := by
  simp only [wave, Complex.ofReal_add, mul_add, Complex.exp_add]

lemma wave_periodic (n : ℤ) : Function.Periodic (wave n) 1 := by
  intro x
  rw [wave_add, show wave n 1 = 1 by
    unfold wave
    rw [Complex.ofReal_one, mul_one, mul_comm _ (n : ℂ), Complex.exp_int_mul_two_pi_mul_I], mul_one]

lemma wave_conj (n : ℤ) (x : ℝ) : conj (wave n x) = wave (-n) x := by
  unfold wave
  rw [← Complex.exp_conj]
  congr 1
  simp [map_ofNat]

lemma shift {f : ℝ → ℂ} (_hf : Continuous f) (hp : Function.Periodic f 1) (a : ℝ) (n : ℤ) :
    coeff (fun x => f (x+a)) n = wave n a * coeff f n := by
  let g (x : ℝ) := f x * wave (-n) x
  have pg : Function.Periodic g 1 := fun x => by simp only [g, hp x, wave_periodic (-n) x]
  have eg : (∫ x in (0 : ℝ)..1, g (x+a)) = coeff f n := by
    rw [intervalIntegral.integral_comp_add_right g, zero_add, add_comm 1 a,
      pg.intervalIntegral_add_eq a 0, zero_add]
    rfl
  have he : wave n a * wave (-n) a = 1 := by
    unfold wave
    rw [← Complex.exp_add, Int.cast_neg]
    ring_nf
    exact Complex.exp_zero
  have h : (fun x => f (x+a) * wave (-n) x) = fun x => wave n a * g (x+a) := by
    funext x
    unfold g
    rw [wave_add, show wave n a * (f (x+a) * (wave (-n) x * wave (-n) a)) =
      f (x+a) * wave (-n) x * (wave n a * wave (-n) a) by ring, he, mul_one]
  change (∫ x in (0 : ℝ)..1, f (x+a) * wave (-n) x) = _
  rw [h, intervalIntegral.integral_const_mul, eg]

lemma real_conj (f : ℝ → ℝ) (n : ℤ) :
    coeff (fun x => (f x : ℂ)) (-n) = conj (coeff (fun x => (f x : ℂ)) n) := by
  unfold coeff
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    ← integral_conj]
  simp only [map_mul, Complex.conj_ofReal, wave_conj]

theorem real_pair (f : ℝ → ℝ) (n : ℤ) (r φ : ℝ)
    (h : coeff (fun x => (f x : ℂ)) n = r * Complex.exp (Complex.I * φ)) (x : ℝ) :
    coeff (fun x => (f x : ℂ)) n * wave n x +
      coeff (fun x => (f x : ℂ)) (-n) * wave (-n) x =
      ((2*r*Real.cos (2*Real.pi*n*x + φ) : ℝ) : ℂ) := by
  rw [real_conj, ← wave_conj, ← map_mul, Complex.add_conj, h, wave, mul_assoc,
    ← Complex.exp_add,
    show Complex.I * φ + 2 * Real.pi * Complex.I * n * x =
      ((2*Real.pi*n*x + φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  simp only [mul_assoc]

theorem half {f : ℝ → ℂ} (hp : Function.Periodic f 1) (hn : f ≠ 0) {c : ℂ}
    (h : ∀ x, f (x + 1/2) = c * f x) : c = 1 ∨ c = -1 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hn
  change f x ≠ 0 at hx
  have e : c^2 * f x = 1 * f x := by
    rw [sq, mul_assoc, ← h, ← h, show x + 1/2 + 1/2 = x + 1 by ring, hp x, one_mul]
  exact sq_eq_one_iff.mp (mul_right_cancel₀ hx e)

theorem m2 (f : ℝ → ℝ) (n : ℤ) :
    let F := fun x => (f x : ℂ)
    coeff F (-n) = conj (coeff F n) ∧
    ∀ r φ : ℝ, coeff F n = r * Complex.exp (Complex.I * φ) → ∀ x : ℝ,
      coeff F n * wave n x + coeff F (-n) * wave (-n) x =
        ((2*r*Real.cos (2*Real.pi*n*x + φ) : ℝ) : ℂ) :=
  ⟨real_conj f n, real_pair f n⟩

theorem m3 {f : ℝ → ℂ} (hf : Continuous f) (hp : Function.Periodic f 1) :
    (∀ a n, coeff (fun x => f (x+a)) n = wave n a * coeff f n) ∧
    (f ≠ 0 → ∀ c : ℂ, (∀ x, f (x + 1/2) = c * f x) → c = 1 ∨ c = -1) :=
  ⟨shift hf hp, fun hn _ => half hp hn⟩

end Arche.Lessons.Astra.ClaimsDevAnaFourierBesselTheConstantStays1.Shifts
