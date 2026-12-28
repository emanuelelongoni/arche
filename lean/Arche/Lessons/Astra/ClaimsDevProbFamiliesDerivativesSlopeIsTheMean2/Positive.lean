import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevProbFamiliesDerivativesSlopeIsTheMean2.Positive

open MeasureTheory ProbabilityTheory Real
open scoped NNReal
noncomputable section

def B (η : ℝ) := 5 * log (1 + exp η)
def G (η : ℝ) := log (√(π / (-η)))

/-- The binomial coefficient is the fixed weight on the six possible counts. -/
def Heads : Prop :=
  ∀ θ : unitInterval, 0 < (θ : ℝ) → (θ : ℝ) < 1 →
    let η := log ((θ : ℝ) / (1 - θ))
    B η = -5 * log (1 - θ) ∧
    (∀ x : ℕ, (binomial 5 θ).real {x} =
      (Nat.choose 5 x : ℝ) * exp (x * η - B η)) ∧
    (∑ x ∈ Finset.range 6, (Nat.choose 5 x : ℝ) * exp (x * η - B η)) = 1 ∧
    (∑ x ∈ Finset.range 6, (Nat.choose 5 x : ℝ) * exp (x * η)) = exp (B η)

def Normal : Prop :=
  ∀ s : ℝ≥0, 0 < s →
    let η := -1 / (2 * (s : ℝ))
    η < 0 ∧ G η = log (√(2 * π * s)) ∧
    (∀ x : ℝ, gaussianPDFReal 0 s x = exp (η * x^2 - G η)) ∧
    (∫ x : ℝ, exp (η * x^2 - G η)) = 1 ∧
    (∫ x : ℝ, exp (η * x^2)) = exp (G η)

theorem heads : Heads := by
  intro θ hp hu
  let η := log ((θ : ℝ) / (1 - θ))
  have hq : 0 < 1 - (θ : ℝ) := sub_pos.mpr hu
  have he : exp η = (θ : ℝ) / (1 - θ) := exp_log (div_pos hp hq)
  have hB : B η = -5 * log (1 - θ) := by
    have e : 1 + exp η = (1 - (θ : ℝ))⁻¹ := by rw [he]; field_simp; ring
    rw [B, e, log_inv]; ring
  have h (x : ℕ) : (binomial 5 θ).real {x} =
      (Nat.choose 5 x : ℝ) * exp (x * η - B η) := by
    rw [binomial_real_singleton]
    by_cases hx : x ≤ 5
    · have h5 : exp (-(B η)) = (1 - (θ : ℝ)) ^ 5 := by
        rw [hB, neg_mul, neg_neg]
        simpa using (exp_natCast_mul (5 : ℕ) (log (1 - θ))).trans (congrArg (· ^ 5) (exp_log hq))
      rw [sub_eq_add_neg _ (B η), exp_add, h5, exp_natCast_mul, he, div_pow,
        pow_sub₀ _ hq.ne' hx]
      ring
    · simp [Nat.choose_eq_zero_of_lt (not_le.mp hx)]
  have total : (∑ x ∈ Finset.range 6, (Nat.choose 5 x : ℝ) * exp (x * η - B η)) = 1 := by
    simp_rw [← h, binomial_real_singleton]
    have e := add_pow (θ : ℝ) (1 - θ) 5
    rw [add_sub_cancel, one_pow] at e
    refine Eq.trans ?_ e.symm
    exact Finset.sum_congr rfl fun x _ => by ring
  refine ⟨hB, h, total, ?_⟩
  simp_rw [exp_sub, ← mul_div_assoc] at total
  rw [← Finset.sum_div, div_eq_iff (exp_pos _).ne', one_mul] at total
  exact total

theorem normal : Normal := by
  intro s hs
  have hp : 0 < (s : ℝ) := by exact_mod_cast hs
  let η := -1 / (2 * (s : ℝ))
  have hG : G η = log (√(2 * π * s)) := by
    have e : π / (-η) = 2 * π * s := by unfold η; field_simp
    rw [G, e]
  have h (x : ℝ) : gaussianPDFReal 0 s x = exp (η * x^2 - G η) := by
    rw [gaussianPDFReal, sub_zero, exp_sub, hG, exp_log (by positivity)]
    unfold η
    rw [show -1 / (2 * (s : ℝ)) * x ^ 2 = -x ^ 2 / (2 * s) by ring]
    ring
  have total : (∫ x : ℝ, exp (η * x^2 - G η)) = 1 := by
    simp_rw [← h]
    exact integral_gaussianPDFReal_eq_one _ hs.ne'
  refine ⟨div_neg_of_neg_of_pos (by norm_num) (by positivity), hG, h, total, ?_⟩
  simp_rw [exp_sub] at total
  rw [integral_div, div_eq_iff (exp_pos _).ne', one_mul] at total
  exact total

theorem certificate : Heads ∧ Normal := ⟨heads, normal⟩

end
end Arche.Lessons.Astra.ClaimsDevProbFamiliesDerivativesSlopeIsTheMean2.Positive
