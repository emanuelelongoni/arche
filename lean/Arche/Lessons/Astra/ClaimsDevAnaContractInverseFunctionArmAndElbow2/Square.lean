import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevAnaContractInverseFunctionArmAndElbow2.Square
open Set Complex
noncomputable section
def f (z : ℂ) := z^2
def centre : ℂ := 3+4*I
def annulus := {z : ℂ | 1 < ‖z‖ ∧ ‖z‖ < 2}

lemma regular (z : ℂ) : (fderiv ℝ f z).IsInvertible ↔ z ≠ 0 := by
  have d := (hasDerivAt_pow 2 z).hasFDerivAt.restrictScalars ℝ
  unfold f
  rw [d.fderiv]
  constructor
  · rintro h rfl
    apply one_ne_zero (α := ℂ)
    apply h.bijective.1
    simp
  · intro hz
    refine ⟨ContinuousLinearEquiv.smulLeft (Units.mk0 (2*z) (by exact mul_ne_zero two_ne_zero hz)),?_⟩
    ext w
    simp [mul_comm]; ring

lemma half (z : ℂ) (h : z ∈ Metric.ball centre 5) : 0 < 3*z.re+4*z.im := by
  rw [Metric.mem_ball,dist_eq_norm] at h
  have q : ‖z-centre‖ ^ 2 < 25 := by nlinarith [norm_nonneg (z-centre)]
  simp [Complex.sq_norm,Complex.normSq_apply,centre] at q
  nlinarith [sq_nonneg z.re,sq_nonneg z.im]

theorem certificate :
    (∀ z, (f z).re = z.re^2 - z.im^2 ∧ (f z).im = 2*z.re*z.im) ∧
    (∀ z w, f z = f w ↔ z = w ∨ z = -w) ∧
    (∀ z, (fderiv ℝ f z).IsInvertible ↔ z ≠ 0) ∧
    InjOn f (Metric.ball centre 1) ∧ InjOn f (Metric.ball centre 5) ∧
    ¬ InjOn f annulus ∧ (∀ z ∈ annulus, (fderiv ℝ f z).IsInvertible) ∧
    InjOn f {z | 0 < z.im} := by
  have disk : InjOn f (Metric.ball centre 5) := by
    intro z hz w hw eq
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with e|e
    · exact e
    subst z
    have a := half _ hz
    simp only [neg_re,neg_im] at a
    linarith [half _ hw]
  refine ⟨?_,fun _ _ => sq_eq_sq_iff_eq_or_eq_neg,regular,disk.mono
    (Metric.ball_subset_ball (by norm_num)),disk,?_,?_,?_⟩
  · intro z
    simp [f,pow_two]
    <;> ring
  · intro h
    have a : ((1.5:ℝ) : ℂ) ∈ annulus := by norm_num [annulus]
    have b : -((1.5:ℝ) : ℂ) ∈ annulus := by simpa [annulus] using a
    have e := h b a (by simp [f])
    norm_num at e
  · intro z hz
    apply (regular _).mpr
    rintro rfl
    norm_num [annulus] at hz
  · intro z hz w hw eq
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with e|e
    · exact e
    subst z
    simp only [mem_ofPred_eq,neg_im] at hz hw
    linarith
end
end Arche.Lessons.Astra.ClaimsDevAnaContractInverseFunctionArmAndElbow2.Square
