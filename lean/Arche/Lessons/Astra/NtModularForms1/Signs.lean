import Arche.Lessons.Astra.NtModularForms1.Series

open Complex
open scoped Real
namespace Arche.Lessons.Astra.NtModularForms1.Signs

open Shared
open Arche.Lessons.ModularForms.FourSquaresTheta (r4)
open Arche.Lessons.ModularForms.FourSquaresEisenstein (sigma)
open Arche.Lessons.ModularForms.FourSquares (fourSquares)

private lemma sum_pos {z : ℂ} (t : ℝ) (f : ℕ → ℝ)
    (hf : ∀ n, 0 ≤ f n) (h1 : 0 < f 1)
    (hs : HasSum (fun n => (f n : ℂ) * cexp (π*I*(t*I))^n) z) :
    ∃ a : ℝ, 0 < a ∧ z = a := by
  let g (n : ℕ) := f n * Real.exp (-π*t)^n
  have he : (π : ℂ)*I*(t*I) = ↑(-π*t : ℝ) := by
    push_cast
    linear_combination (π : ℂ)*t*Complex.I_sq
  have hg : HasSum (fun n => (g n : ℂ)) z := by
    simpa only [g, ofReal_mul, ofReal_pow, ofReal_exp, he] using hs
  have s : Summable g := Complex.summable_ofReal.mp hg.summable
  refine ⟨∑' n, g n, s.tsum_pos (fun n => mul_nonneg (hf n) (by positivity)) 1
    (mul_pos h1 (by positivity)), ?_⟩
  rw [Complex.ofReal_tsum, hg.tsum_eq]

private lemma posU (t : ℝ) (ht : 0 < t) : ∃ a : ℝ, 0 < a ∧ U (t*I) = a := by
  refine sum_pos t (fun n => if Odd n then 16 * (sigma n : ℝ) else 0) ?_ ?_ ?_
  · intro n
    have h : 0 ≤ sigma n := Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
    split <;> positivity
  · simp [sigma]
  · simpa only [apply_ite Complex.ofReal, ofReal_mul, ofReal_intCast, ofReal_ofNat,
      ofReal_zero] using Series.seriesU (z := t*I) (by simpa using ht)

private lemma posV (t : ℝ) (ht : 0 < t) : ∃ b : ℝ, 0 < b ∧ V (t*I) = b := by
  refine sum_pos t (fun n => (r4 n : ℝ)) (fun _ => by positivity) ?_ ?_
  · norm_num [fourSquares 1 le_rfl, Finset.filter_singleton]
  · simpa only [ofReal_natCast] using Series.seriesV (z := t*I) (by simpa using ht)

/-- nt.modforms.level-two.proof, step 4. Positive real values on the imaginary axis
from the two nonnegative series and the inversion formula for W. -/
theorem positive (t : ℝ) (ht : 0 < t) :
    ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ U (t*I) = a ∧ V (t*I) = b ∧ W (t*I) = c := by
  obtain ⟨a, ha, ea⟩ := posU t ht
  obtain ⟨b, hb, eb⟩ := posV t ht
  obtain ⟨d, hd, ed⟩ := posU t⁻¹ (inv_pos.mpr ht)
  refine ⟨a, b, (t⁻¹)^2*d, ha, hb, by positivity, ea, eb, ?_⟩
  have hw := (Series.invs (z := (t⁻¹ : ℝ)*I) (by simpa using inv_pos.mpr ht)).2.2
  have e : -1 / ((t⁻¹ : ℝ) * I : ℂ) = t*I := by
    rw [div_eq_iff (mul_ne_zero (by exact_mod_cast (inv_pos.mpr ht).ne') I_ne_zero),
      ofReal_inv, mul_mul_mul_comm, mul_inv_cancel₀ (by exact_mod_cast ht.ne'), I_mul_I, one_mul]
  rw [e, ed, mul_pow, I_sq] at hw
  rw [hw, ofReal_mul, ofReal_pow]
  ring

end Arche.Lessons.Astra.NtModularForms1.Signs
