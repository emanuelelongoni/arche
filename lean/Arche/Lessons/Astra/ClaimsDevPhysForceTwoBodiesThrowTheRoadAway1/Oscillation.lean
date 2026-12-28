import Mathlib

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevPhysForceTwoBodiesThrowTheRoadAway1.Oscillation
open Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The displacement in a frame rotated by the oscillator phase is constant. -/
lemma oscillates (τ : ℝ) (h : 0 < τ) (r v : ℝ → E)
    (d : ∀ t, HasDerivAt r (v t) t)
    (dd : ∀ t, HasDerivAt v ((-1 / τ^2) • r t) t) :
    Function.Periodic r (2 * π * τ) := by
  intro t
  let A (s : ℝ) := (s-t)/τ
  let B (s : ℝ) := cos (A s) • r s - (τ * sin (A s)) • v s
  have dz (s : ℝ) : HasDerivAt B 0 s := by
    have da : HasDerivAt A (1/τ) s := ((hasDerivAt_id' s).sub_const t).div_const τ
    apply ((da.cos.smul (d s)).sub ((da.sin.const_mul τ).smul (dd s))).congr_deriv
    simp only [smul_smul]
    rw [show τ * (cos (A s) * (1 / τ)) = cos (A s) by field_simp,
        show τ * sin (A s) * (-1 / τ^2) = -sin (A s) * (1/τ) by field_simp]
    abel
  have c := is_const_of_deriv_eq_zero (fun s => (dz s).differentiableAt)
    (fun s => (dz s).deriv) (t+2*π*τ) t
  simpa [B,A,mul_div_cancel_right₀ _ h.ne'] using c

theorem spring (m₁ m₂ k : ℝ) (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hk : 0 < k) :
    let μ := m₁*m₂/(m₁+m₂)
    μ < m₁ ∧ ∀ s v a : ℝ → ℝ, (∀ t, HasDerivAt s (v t) t) →
      (∀ t, HasDerivAt v (a t) t) → (∀ t, μ * a t = -k * s t) →
      Function.Periodic s (2 * π * √(μ/k)) := by
  intro μ
  have hm : 0 < μ := by unfold μ; positivity
  constructor
  · apply (div_lt_iff₀ (by positivity : 0 < m₁+m₂)).mpr
    nlinarith
  intro s v a d dd law
  apply oscillates _ (by positivity) s v d
  intro t
  apply (dd t).congr_deriv
  rw [sq_sqrt (by positivity),smul_eq_mul]
  field_simp
  linear_combination law t

def period (γ m₁ m₂ a : ℝ) : ℝ := 2 * π * √(a^3 / (γ * (m₁ + m₂)))

lemma period_sq (γ m₁ m₂ a : ℝ) (hg : 0 < γ) (h₁ : 0 < m₁) (h₂ : 0 ≤ m₂)
    (ha : 0 < a) :
    (period γ m₁ m₂ a)^2 = 4 * π^2 * a^3 / (γ * (m₁ + m₂)) := by
  rw [period,mul_pow,sq_sqrt (by positivity)]
  ring

/-- Nonnegative secondary mass includes the reference orbit with zero secondary mass. -/
theorem orbit (γ m₁ m₂ a : ℝ) (hg : 0 < γ) (h₁ : 0 < m₁) (h₂ : 0 ≤ m₂)
    (ha : 0 < a) (r v : ℝ → E) (rad : ∀ t, ‖r t‖ = a)
    (d : ∀ t, HasDerivAt r (v t) t)
    (dd : ∀ t, HasDerivAt v ((-γ * (m₁+m₂) / ‖r t‖^3) • r t) t) :
    0 < period γ m₁ m₂ a ∧ Function.Periodic r (period γ m₁ m₂ a) ∧
    (period γ m₁ m₂ a)^2 = 4 * π^2 * a^3 / (γ * (m₁+m₂)) ∧
    (m₂ = m₁/1047 → 1 - 1/2090 < period γ m₁ m₂ a / period γ m₁ 0 a ∧
      period γ m₁ m₂ a / period γ m₁ 0 a < 1 - 1/2100) := by
  refine ⟨by unfold period; positivity, ?_, period_sq _ _ _ _ hg h₁ h₂ ha, ?_⟩
  · unfold period
    apply oscillates _ (by positivity) r v d
    intro t
    apply (dd t).congr_deriv
    rw [rad, sq_sqrt (by positivity)]
    congr 1
    field_simp
  · intro e
    have hr : 0 < period γ m₁ m₂ a / period γ m₁ 0 a := by unfold period; positivity
    have sq : (period γ m₁ m₂ a / period γ m₁ 0 a)^2 = 1047/1048 := by
      rw [div_pow,period_sq _ _ _ _ hg h₁ h₂ ha,period_sq _ _ _ _ hg h₁ le_rfl ha,e]
      field_simp
      ring
    constructor <;> nlinarith

end Arche.Lessons.Astra.ClaimsDevPhysForceTwoBodiesThrowTheRoadAway1.Oscillation
