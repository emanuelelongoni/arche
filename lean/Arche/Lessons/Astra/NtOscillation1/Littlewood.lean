import Arche.Lessons.Astra.NtOscillation1.Boundary
import Arche.Lessons.Astra.NtOscillation1.Link
namespace Arche.Lessons.Astra.NtOscillation1.Littlewood
open Link Sided Filter Set
open Arche.Lessons.ExplicitFormula.Zeros

lemma err (u : ℝ) : Mellin.err (1/2) u = ratio (1/2) (Real.exp u) := by
  rw [Mellin.err,ratio,Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,
    neg_mul,Real.exp_neg,mul_comm (1/2:ℝ) u]
  exact (div_eq_mul_inv _ _).symm

theorem weighted (B : ℝ) :
    (∃ᶠ x in atTop, B < (Chebyshev.psi x-x)/Real.sqrt x) ∧
    (∃ᶠ x in atTop, (Chebyshev.psi x-x)/Real.sqrt x < B) := by
  simp only [Real.sqrt_eq_rpow,Filter.Frequently,not_lt]
  have rh (K : ℝ) (h : (∀ᶠ x in atTop, ratio (1/2) x ≤ K) ∨
      (∀ᶠ x in atTop, -K ≤ ratio (1/2) x)) : ∀ z ∈ Arche.Lessons.ExplicitFormula.Zeros.strip, z.re = 1/2 := by
    intro z hz
    obtain ⟨h1,h2⟩ := Sided.strip le_rfl (by norm_num) K h hz.2.1 hz.2.2 hz.1
    linarith
  constructor
  · intro h
    have hg := Boundary.certificate B (-1) (.inr rfl) (by
      filter_upwards [Real.tendsto_exp_atTop.eventually h] with u hu
      rw [err, ratio]
      linarith)
    exact impossible (rh B (.inl h)) (K := B) (.inr rfl) hg
  · intro h
    have hg := Boundary.certificate (-B) 1 (.inl rfl) (by
      filter_upwards [Real.tendsto_exp_atTop.eventually h] with u hu
      rw [err, ratio]
      linarith)
    exact impossible (rh (-B) (.inr (by rw [neg_neg]; exact h))) (K := -B) (.inl rfl) hg
end Arche.Lessons.Astra.NtOscillation1.Littlewood
