import Mathlib
import Arche.Lessons.ComplexAnalysis.CauchyFormula
import Arche.Lessons.ComplexAnalysis.PowerSeries
namespace Arche.Lessons.ComplexAnalysis.Analytic
open Arche.Lessons.ComplexAnalysis.PowerSeries CauchyFormula Complex Metric Set
noncomputable section

def coefficient (f : ℂ → ℂ) (a : ℂ) (r : ℝ) (k : ℕ) :=
  (2*Real.pi*I)⁻¹ * circleIntegral (fun w => f w / (w-a)^(k+1)) a r

def taylor (f : ℂ → ℂ) (a : ℂ) (k : ℕ) := iteratedDeriv k f a / k.factorial

variable {U : Set ℂ} {f : ℂ → ℂ} {a : ℂ} {R r : ℝ}

lemma roomBall (a : ℂ) (r : ℝ) : Room (ball a r) a := by
  intro z hz
  rw [mem_ball,dist_eq_norm] at hz
  obtain ⟨s,h,k⟩ := exists_between hz
  exact ⟨s,h,closedBall_subset_ball k⟩

lemma circleExpansion (ho : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hr : 0 < r) (sub : closedBall a r ⊆ U) :
    Expansion (ball a r) a (coefficient f a r) f := by
  intro z hz
  rw [mem_ball,dist_eq_norm] at hz
  have H := geometric (hf.continuousOn.mono (sphere_subset_closedBall.trans sub)) hz
  have E := H.mul_left ((2*Real.pi*I : ℂ)⁻¹)
  rw [← (cauchyFormula ho hf hr sub).2.1 z hz] at E
  refine E.congr_fun ?_
  intro n
  unfold coefficient
  ring

lemma independent (ho : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hr : 0 < r) (sub : closedBall a r ⊆ U) :
    coefficient f a r = taylor f a := by
  have ps := onDomain (roomBall a r) (mem_ball_self hr) (circleExpansion ho hf hr sub)
  exact funext fun n => (ps.2 n).2

lemma coefficientBound (hr : 0 < r) {M : ℝ} (h : ∀ w ∈ sphere a r, ‖f w‖ ≤ M)
    (k : ℕ) : ‖coefficient f a r k‖ ≤ M/r^k := by
  have H (w : ℂ) (hw : w ∈ sphere a r) : ‖f w / (w-a)^(k+1)‖ ≤ M/r^(k+1) := by
    rw [norm_div,norm_pow,← dist_eq_norm,mem_sphere.mp hw]
    exact div_le_div_of_nonneg_right (h w hw) (by positivity)
  have E := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const
    (f := fun w => f w/(w-a)^(k+1)) hr.le H
  exact E.trans (le_of_eq (by rw [pow_succ]; field_simp))

lemma wholeDisc (ho : IsOpen U) (hf : DifferentiableOn ℂ f U) (sub : ball a R ⊆ U) :
    Expansion (ball a R) a (taylor f a) f := by
  intro z hz
  obtain ⟨r,hz',hr⟩ := exists_between (mem_ball.mp hz)
  have pos := dist_nonneg.trans_lt hz'
  have small := (closedBall_subset_ball hr).trans sub
  have H := circleExpansion ho hf pos small
  rw [independent ho hf pos small] at H
  exact H z (mem_ball.mpr hz')

lemma allOrders (ho : IsOpen U) (hf : DifferentiableOn ℂ f U) (n : ℕ) :
    DifferentiableOn ℂ (iteratedDeriv n f) U := by
  intro z hz
  obtain ⟨s,hs,sub⟩ := Metric.isOpen_iff.mp ho z hz
  have E := wholeDisc ho hf sub
  exact ((onDomain (roomBall z s) (mem_ball_self hs) E).2 n).1 z
    (mem_ball_self hs) |>.differentiableWithinAt

/-- ana.complex.analytic.proof. A single sequence works throughout the disc.
Every smaller circle recovers it and gives the stated estimate. -/
theorem analytic (ho : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (_hR : 0 < R) (sub : ball a R ⊆ U) :
    (∃ b : ℕ → ℂ, Expansion (ball a R) a b f ∧
      ∀ r : ℝ, 0 < r → r < R → ∀ k : ℕ,
        b k = coefficient f a r k ∧
        ∀ M : ℝ, (∀ w ∈ sphere a r, ‖f w‖ ≤ M) → ‖b k‖ ≤ M/r^k) ∧
    (∀ n : ℕ, DifferentiableOn ℂ (iteratedDeriv n f) U) ∧
    DifferentiableOn ℂ (deriv f) U := by
  refine ⟨⟨taylor f a,wholeDisc ho hf sub,?_⟩,allOrders ho hf,?_⟩
  · intro r hr hrR k
    rw [← independent ho hf hr ((closedBall_subset_ball hrR).trans sub)]
    exact ⟨rfl,fun _ h => coefficientBound hr h k⟩
  · simpa using allOrders ho hf 1
end
end Arche.Lessons.ComplexAnalysis.Analytic
