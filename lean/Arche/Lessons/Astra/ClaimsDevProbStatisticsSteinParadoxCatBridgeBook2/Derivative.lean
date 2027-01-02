import Mathlib
import Arche.Lessons.Statistics.SteinLemma

namespace Arche.Lessons.Astra.ClaimsDevProbStatisticsSteinParadoxCatBridgeBook2.Derivative

open MeasureTheory ProbabilityTheory Arche.Lessons.Statistics.SteinLemma

noncomputable abbrev Q := gaussianReal 1 1

private lemma exchange (g d : ℝ → ℝ) (hd : ∀ z, HasDerivAt g (d z) z)
    (hc : Continuous d) (hi : Integrable d Q) :
    Integrable (fun z => (z - 1) * g z) Q ∧
      (∫ z, (z - 1) * g z ∂Q) = ∫ z, d z ∂Q := by
  have he : deriv g = d := funext fun z => (hd z).deriv
  have hQ : Arche.Lessons.Statistics.Defs.HasDensity volume Q (f 1 1) := by
    simpa [Q] using gaussian_density (s := 1) (by norm_num) 1
  simpa [he] using steinLemma (by norm_num : (0:ℝ) < 1) hQ
    (g := g) (fun z => (hd z).differentiableAt) (by rwa [he]) (by rwa [he])

theorem exchange_for_a_derivative :
    Integrable (fun z => (z - 1) * z^2) Q ∧
    Integrable (fun z => (z - 1) * z^3) Q ∧
    Integrable (fun z => (z - 1)^2) Q ∧
    (∫ z, (z - 1) * z^2 ∂Q) = 2 ∧
    (∫ z, (z - 1) * z^3 ∂Q) = 6 ∧
    (∫ z, (z - 1)^2 ∂Q) = 1 ∧
    (∫ z, z^2 ∂Q) = 2 := by
  have hm : (∫ z, z ∂Q) = 1 := integral_id_gaussianReal
  have hl : MemLp (fun z => z) 2 Q := memLp_id_gaussianReal' _ (by simp)
  have hi := hl.integrable (by norm_num)
  obtain ⟨hv, h1⟩ := exchange (fun z => z - 1) (fun _ => 1)
    (fun z => (hasDerivAt_id' z).sub_const 1) continuous_const (integrable_const _)
  simp only [← sq, integral_const, probReal_univ, one_smul] at hv h1
  have h2 : (∫ z, z^2 ∂Q) = 2 := by
    have eq (z : ℝ) : z^2 = (z - 1)^2 + 2*z - 1 := by ring
    rw [show (fun z : ℝ => z^2) = (fun z : ℝ => (z-1)^2 + 2*z - 1) from funext eq]
    rw [integral_sub (f := fun z => (z-1)^2 + 2*z) (hv.add (hi.const_mul 2))
      (integrable_const _), integral_add hv (hi.const_mul 2), integral_const_mul, hm, h1]
    norm_num
  obtain ⟨ha, a⟩ := exchange (fun z => z^2) (fun z => 2*z)
    (fun z => by simpa using! (hasDerivAt_id' z).pow 2) (by fun_prop) (hi.const_mul 2)
  obtain ⟨hb, b⟩ := exchange (fun z => z^3) (fun z => 3*z^2)
    (fun z => by simpa using! (hasDerivAt_id' z).pow 3) (by fun_prop) (hl.integrable_sq.const_mul 3)
  rw [integral_const_mul, hm, mul_one] at a
  rw [integral_const_mul, h2] at b
  exact ⟨ha, hb, hv, a, by norm_num [b], h1, h2⟩

end Arche.Lessons.Astra.ClaimsDevProbStatisticsSteinParadoxCatBridgeBook2.Derivative
