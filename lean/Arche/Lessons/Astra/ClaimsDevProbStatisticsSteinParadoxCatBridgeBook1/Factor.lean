import Mathlib

set_option autoImplicit false
noncomputable section

namespace Arche.Lessons.Astra.ClaimsDevProbStatisticsSteinParadoxCatBridgeBook1.Factor

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

private lemma coordinate (m c : ℝ) (e : Ω → ℝ) (he : MemLp e 2 P)
    (hmean : ∫ ω, e ω ∂P = 0) (hvar : variance e P = 1) :
    Integrable (fun ω => (c * (m + e ω) - m)^2) P ∧
    (∫ ω, (c * (m + e ω) - m)^2 ∂P) = c^2 + (1-c)^2 * m^2 := by
  have second : (∫ ω, (e ω)^2 ∂P) = 1 := by
    simpa [variance_eq_integral he.aemeasurable, hmean] using hvar
  have h : (fun ω => (c * (m + e ω) - m)^2) =
      fun ω => c^2 * (e ω)^2 + (2*c*(c-1)*m) * e ω + (1-c)^2 * m^2 := by
    funext ω
    ring
  have i₁ := he.integrable_sq.const_mul (c^2)
  have i₂ := (he.integrable one_le_two).const_mul (2*c*(c-1)*m)
  rw [h]
  refine ⟨(i₁.add i₂).add (integrable_const _), ?_⟩
  erw [integral_add (i₁.add i₂) (integrable_const _), integral_add i₁ i₂,
    integral_const_mul, integral_const_mul, second, hmean]
  simp

private lemma minimum (D M : ℝ) (hd : 0 < D) (hm : 0 ≤ M) (c : ℝ) :
    (∀ b : ℝ, c^2*D + (1-c)^2*M ≤ b^2*D + (1-b)^2*M) ↔ c = M / (M + D) := by
  have hp : 0 < M + D := by positivity
  have identity (b : ℝ) :
      b^2*D + (1-b)^2*M = M * D / (M+D) + (M+D) * (b - M / (M+D))^2 := by
    field_simp
    ring
  constructor
  · intro h
    have le := h (M / (M+D))
    rw [identity, identity, sub_self, zero_pow (by decide), mul_zero, add_zero] at le
    by_contra ne
    exact (not_lt_of_ge le) (lt_add_of_pos_right _ (mul_pos hp (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))))
  · rintro rfl b
    rw [identity, identity b, sub_self, zero_pow (by decide), mul_zero, add_zero]
    exact le_add_of_nonneg_right (by positivity)

/-- Each error has mean zero and variance one. The coordinates need not be uncorrelated. -/
theorem factor {d : ℕ} (hd : 0 < d) (m : EuclideanSpace ℝ (Fin d))
    (e : Ω → EuclideanSpace ℝ (Fin d))
    (he : ∀ i, MemLp (fun ω => e ω i) 2 P)
    (hmean : ∀ i, (∫ ω, e ω i ∂P) = 0)
    (hvar : ∀ i, variance (fun ω => e ω i) P = 1) :
    let X := fun ω => m + e ω
    let risk := fun c : ℝ => ∫ ω, ‖c • X ω - m‖^2 ∂P
    (∀ c : ℝ, Integrable (fun ω => ‖c • X ω - m‖^2) P ∧
      risk c = c^2*d + (1-c)^2*‖m‖^2) ∧
    (∀ c : ℝ, (∀ b, risk c ≤ risk b) ↔ c = ‖m‖^2 / (‖m‖^2 + d)) := by
  intro X risk
  have formula (c : ℝ) : Integrable (fun ω => ‖c • X ω - m‖^2) P ∧
      risk c = c^2*d + (1-c)^2*‖m‖^2 := by
    have comp (i : Fin d) := coordinate P (m i) c _ (he i) (hmean i) (hvar i)
    have h : (fun ω => ‖c • X ω - m‖^2) =
        fun ω => ∑ i, (c * (m i + e ω i) - m i)^2 := by
      funext ω
      simp [X, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, mul_add]
    unfold risk
    rw [h]
    refine ⟨integrable_finsetSum _ (fun i _ => (comp i).1), ?_⟩
    rw [integral_finsetSum _ (fun i _ => (comp i).1),
      Finset.sum_congr rfl (fun i _ => (comp i).2), Finset.sum_add_distrib, ← Finset.mul_sum]
    simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, mul_comm]
  refine ⟨formula, fun c => ?_⟩
  simp only [fun b => (formula b).2]
  exact minimum d (‖m‖^2) (by exact_mod_cast hd) (sq_nonneg _) c

end Arche.Lessons.Astra.ClaimsDevProbStatisticsSteinParadoxCatBridgeBook1.Factor
