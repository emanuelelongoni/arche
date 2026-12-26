import Mathlib

open scoped Real
open MeasureTheory
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaFourierBesselTheConstantStays2.Cosines

/-- Frequency zero includes the constants. Arbitrary complex coefficients are allowed. -/
def allowed (u : ℝ → ℂ) : Prop :=
  ∃ (s : Finset ℕ) (c : ℕ → ℂ), ∀ x : ℝ,
    u x = ∑ n ∈ s, c n * (Real.cos (2*π*n*x) : ℂ)

def meanSquare (u : ℝ → ℂ) : ℝ := ∫ x in (0:ℝ)..1, ‖u x‖ ^ 2
def best (x : ℝ) : ℂ := 3 * (Real.cos (2*π*x) : ℂ)
def missed (x : ℝ) : ℂ := 4 * (Real.sin (2*π*x) : ℂ)
def target (x : ℝ) : ℂ := best x + missed x

lemma regular {u : ℝ → ℂ} (hu : allowed u) :
    Continuous u ∧ ∀ x, u (1-x) = u x := by
  obtain ⟨s,c,e⟩ := hu
  constructor
  · rw [funext e]; fun_prop
  · intro x
    rw [e, e]
    apply Finset.sum_congr rfl
    intro n _
    rw [show 2*π*n*(1-x) = n*(2*π) - 2*π*n*x by ring, Real.cos_nat_mul_two_pi_sub]

lemma permitted : allowed best := by
  exact ⟨{1}, fun _ => 3, fun x => by simp [best]⟩

lemma sine : (∫ x in (0:ℝ)..1, Real.sin (2*π*x)^2) = 1/2 := by
  have ne : 2*π ≠ 0 := by positivity
  rw [intervalIntegral.integral_comp_mul_left (fun x => Real.sin x ^ 2) ne,
    mul_zero, mul_one, integral_sin_sq, Real.sin_two_pi, Real.sin_zero, smul_eq_mul]
  field_simp
  ring

lemma eight : meanSquare missed = 8 := by
  have e (x : ℝ) : ‖missed x‖^2 = 16 * Real.sin (2*π*x)^2 := by
    rw [missed, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    norm_num
  simp only [meanSquare, e, intervalIntegral.integral_const_mul, sine]
  norm_num

/-- Reflection leaves each cosine fixed and changes the sign of the sine.
Adding the reflected and original squared errors removes the cross term. -/
lemma distance {u : ℝ → ℂ} (hu : allowed u) :
    meanSquare (fun x => target x - u x) = meanSquare (fun x => best x - u x) + 8 := by
  let v (x : ℝ) := best x - u x
  let A (x : ℝ) := ‖target x - u x‖^2
  obtain ⟨cu,eu⟩ := regular hu
  obtain ⟨cb,eb⟩ := regular permitted
  have cm : Continuous missed := by unfold missed; fun_prop
  have cv : Continuous v := cb.sub cu
  have ca : Continuous A := by unfold A target; fun_prop
  have mirror (x : ℝ) : missed (1-x) = -missed x := by
    rw [missed, missed, show 2*π*(1-x) = 2*π - 2*π*x by ring, Real.sin_two_pi_sub]
    simp
  have e (x : ℝ) : A x + A (1-x) = 2 * (‖v x‖^2 + ‖missed x‖^2) := by
    unfold A target
    rw [eb, mirror, eu, show best x + missed x - u x = v x + missed x by unfold v; ring,
      show best x + -missed x - u x = v x - missed x by unfold v; ring]
    exact parallelogram_law_with_norm ℂ _ _
  have reflect : (∫ x in (0:ℝ)..1, A (1-x)) = ∫ x in (0:ℝ)..1, A x := by
    rw [intervalIntegral.integral_comp_sub_left A, sub_self, sub_zero]
  have c1 : Continuous (fun x : ℝ => A (1-x)) := by fun_prop
  have it := intervalIntegral.integral_add (μ := volume) (ca.intervalIntegrable (0:ℝ) 1)
    (c1.intervalIntegrable 0 1)
  have vc : Continuous (fun x => ‖v x‖^2) := by fun_prop
  have mc : Continuous (fun x => ‖missed x‖^2) := by fun_prop
  simp_rw [e, intervalIntegral.integral_const_mul, reflect] at it
  rw [intervalIntegral.integral_add (vc.intervalIntegrable 0 1) (mc.intervalIntegrable 0 1)] at it
  change 2 * (meanSquare v + meanSquare missed) =
    meanSquare (fun x => target x - u x) + meanSquare (fun x => target x - u x) at it
  rw [eight] at it
  change meanSquare (fun x => target x - u x) = meanSquare v + 8
  linarith

theorem only_cosines :
    (∫ x in (0:ℝ)..1, Real.sin (2*π*x)^2) = 1/2 ∧
    meanSquare missed = 8 ∧
    (∀ u, allowed u → meanSquare (fun x => target x - u x) =
      meanSquare (fun x => best x - u x) + 8) ∧
    allowed best ∧ meanSquare (fun x => target x - best x) = 8 ∧
    IsLeast {y : ℝ | ∃ u, allowed u ∧ meanSquare (fun x => target x - u x) = y} 8 := by
  have att : meanSquare (fun x => target x - best x) = 8 := by
    simpa [target] using eight
  refine ⟨sine, eight, fun _ => distance, permitted, att, ⟨best, permitted, att⟩, ?_⟩
  rintro _ ⟨u,hu,rfl⟩
  rw [distance hu]
  exact le_add_of_nonneg_left (intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _)

end Arche.Lessons.Astra.ClaimsDevAnaFourierBesselTheConstantStays2.Cosines
