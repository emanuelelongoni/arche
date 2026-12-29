import Mathlib

open Real
open scoped BigOperators

namespace Arche.Lessons.Astra.ClaimsDevGeoEightBoundCountedTwice2.Waves

noncomputable section

def wave (k x : ℝ) : ℝ := cos (2*π*k*x)
def f0 (x : ℝ) : ℝ := 1 + 3*wave 1 x
def f1 (x : ℝ) : ℝ := 1 - wave 1 x
def f2 (x : ℝ) : ℝ := 1 + wave 1 x + 2*wave 2 x
def f3 (x : ℝ) : ℝ := 1 + wave 1 x - wave 2 x/2

theorem wave_periodic (k m : ℤ) (x : ℝ) :
    wave k (x + m) = wave k x := by
  unfold wave
  rw [show 2*π*(k : ℝ)*(x + m) = 2*π*k*x + ((k*m : ℤ) : ℝ)*(2*π) by push_cast; ring]
  exact cos_add_int_mul_two_pi _ _

def total {N : ℕ} (f : ℝ → ℝ) (p : Fin N → ℝ) := ∑ j, ∑ l, f (p j-p l)

def good (f : ℝ → ℝ) : Prop := ∀ n : ℕ, ∀ p : Fin n → ℝ, (n : ℝ)^2 ≤ total f p

private theorem waves_nonneg (k : ℝ) {N : ℕ} (p : Fin N → ℝ) :
    0 ≤ total (wave k) p := by
  let c (i : Fin N) := cos (2*π*k*p i)
  let s (i : Fin N) := sin (2*π*k*p i)
  have he (j l : Fin N) : wave k (p j-p l) = c j*c l + s j*s l := by
    unfold wave c s
    rw [mul_sub, cos_sub]
  unfold total
  simp_rw [he, Finset.sum_add_distrib]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  simpa only [pow_two] using add_nonneg (sq_nonneg (∑ j, c j)) (sq_nonneg (∑ j, s j))

theorem which_functions :
    good f0 ∧ ¬ good f1 ∧ good f2 ∧ ¬ good f3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro N p
    have hh := waves_nonneg 1 p
    unfold total f0
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    unfold total at hh
    simp only [← Finset.mul_sum]
    nlinarith
  · intro h
    have h' := h 1 (fun _ => 0)
    norm_num [total, f1, wave] at h'
  · intro N p
    have h₁ := waves_nonneg 1 p
    have h₂ := waves_nonneg 2 p
    unfold total f2
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    unfold total at h₁ h₂
    simp only [← Finset.mul_sum]
    nlinarith
  · intro h
    have h' := h 2 (![0,1/2] : Fin 2 → ℝ)
    have h0 : total f3 (![0,1/2] : Fin 2 → ℝ) = 2 := by
      unfold total f3 wave
      rw [Fin.sum_univ_two]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      norm_num
      rw [show 2*π*(1/2) = π by ring, show 2*π*2*(1/2) = 2*π by ring]
      norm_num [cos_neg, cos_pi, cos_two_pi]
    rw [h0] at h'
    norm_num at h'

end

end Arche.Lessons.Astra.ClaimsDevGeoEightBoundCountedTwice2.Waves
