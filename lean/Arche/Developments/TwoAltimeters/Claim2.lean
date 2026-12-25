import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

set_option autoImplicit false

/-!
Certificate for the claim `m2` of `dev.ana.linearise.antiderivatives.two-altimeters`, stated in the
section "A bound along the road", the cut plane.

The Euclidean plane is `ℂ` as a real space: the point `(x, y)` is `⟨x, y⟩`, and `‖z‖` is the distance
from 0. The angle is Mathlib's `Complex.arg`; the certificate says that it is the angle meant.
-/

namespace Arche.Developments.TwoAltimeters.Claim2

open Complex Set

/-- The plane without the points `(x, 0)` with `x ≤ 0`. -/
def cutPlane : Set ℂ := {z | ¬ (z.im = 0 ∧ z.re ≤ 0)}

theorem cutPlane_eq : cutPlane = slitPlane := by
  ext z
  simp only [cutPlane, Set.mem_ofPred_eq, mem_slitPlane_iff]
  by_cases h : z.im = 0 <;> simp [h]

/-- The derivative of the angle at `z`: it takes the step `h` to the imaginary part of `h / z`. -/
noncomputable def D (z : ℂ) : ℂ →L[ℝ] ℝ := imCLM.comp (ContinuousLinearMap.mul ℝ ℂ z⁻¹)

theorem hasFDerivAt_arg {z : ℂ} (hz : z ∈ cutPlane) : HasFDerivAt arg (D z) z := by
  rw [cutPlane_eq] at hz
  have h := imCLM.hasFDerivAt.comp z ((hasDerivAt_log hz).hasFDerivAt.restrictScalars ℝ)
  have e : (imCLM ∘ log : ℂ → ℝ) = arg := funext fun w => log_im w
  rw [e] at h
  refine h.congr_fderiv ?_
  ext w
  simp [D, mul_comm]

theorem norm_D {z : ℂ} (hz : z ≠ 0) : ‖D z‖ = 1 / ‖z‖ := by
  have hpos : 0 < ‖z‖ := norm_pos_iff.2 hz
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
    calc ‖D z h‖ = |(z⁻¹ * h).im| := rfl
      _ ≤ ‖z⁻¹ * h‖ := abs_im_le_norm _
      _ = 1 / ‖z‖ * ‖h‖ := by rw [norm_mul, norm_inv, one_div]
  · have h := (D z).le_opNorm (z * I)
    have e : D z (z * I) = 1 := by
      change (z⁻¹ * (z * I)).im = 1
      rw [inv_mul_cancel_left₀ hz, I_im]
    rw [e, norm_mul, norm_I, mul_one, norm_one] at h
    rwa [div_le_iff₀ hpos]

/-- The point `(-2, 0.1)`. -/
noncomputable def p : ℂ := ⟨-2, 1 / 10⟩

/-- The point `(-2, -0.1)`. -/
noncomputable def q : ℂ := ⟨-2, -(1 / 10)⟩

/-- The angle of the upper point is more than 3. -/
theorem arg_p : 3 < arg p := by
  have hn : 2 ≤ ‖p‖ := by
    have := abs_re_le_norm p
    norm_num [p] at this ⊢
    exact this
  have hsin : Real.sin (arg p) ≤ 1 / 20 := by
    rw [sin_arg, div_le_iff₀ (by linarith)]
    change (1 / 10 : ℝ) ≤ _
    linarith
  have hhalf : Real.pi / 2 < arg p := by
    by_contra h
    rcases arg_le_pi_div_two_iff.1 (not_lt.1 h) with h | h <;> norm_num [p] at h
  have hpi := Real.pi_gt_d2
  have hle := Real.mul_le_sin (x := Real.pi - arg p) (by linarith [arg_le_pi p]) (by linarith)
  rw [Real.sin_pi_sub] at hle
  by_contra h
  have h1 : 2 / Real.pi * (Real.pi - 3) ≤ 1 / 20 := by
    refine le_trans ?_ (hle.trans hsin)
    gcongr
    linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos] at h1
  linarith

theorem arg_q : arg q = -arg p := by
  have h : q = (starRingEnd ℂ) p := by apply Complex.ext <;> simp [p, q]
  rw [h, arg_conj, ite_eq_right]
  intro h
  have := (arg_eq_pi_iff.1 h).2
  norm_num [p] at this

/-- The claim `m2`. -/
theorem certificate :
    IsOpen cutPlane ∧
    -- each point of the cut plane has exactly one angle in `(-π, π)`, namely `arg z`
    (∀ z ∈ cutPlane, 0 < ‖z‖ ∧ ∀ θ : ℝ, (θ ∈ Ioo (-Real.pi) Real.pi ∧
      z.re = ‖z‖ * Real.cos θ ∧ z.im = ‖z‖ * Real.sin θ) ↔ θ = arg z) ∧
    -- the angle is differentiable, and its derivative has the norm `1 / r`
    (∀ z ∈ cutPlane, HasFDerivAt arg (D z) z ∧ ‖D z‖ = 1 / ‖z‖) ∧
    -- the two points, their distance and their angles
    (p ∈ cutPlane ∧ q ∈ cutPlane ∧ ‖p - q‖ = 0.2 ∧ 6 < arg p - arg q) ∧
    -- the segment between them does not lie in the set
    ¬ segment ℝ p q ⊆ cutPlane ∧
    -- on it, outside the cut, the norm is at most `1/2`
    (∀ z ∈ segment ℝ p q, z ∈ cutPlane → ‖D z‖ ≤ 1 / 2) ∧
    -- so the bound along the segment would fail
    ¬ |arg p - arg q| ≤ 1 / 2 * ‖p - q‖ := by
  have ne0 : ∀ z ∈ cutPlane, z ≠ 0 := by
    rintro z hz rfl
    exact hz ⟨rfl, le_rfl⟩
  have hdist : ‖p - q‖ = 0.2 := by
    have : p - q = ((1 / 5 : ℝ) : ℂ) * I := by apply Complex.ext <;> norm_num [p, q]
    rw [this, norm_mul, norm_I, norm_real]
    norm_num
  have hbig : 6 < arg p - arg q := by rw [arg_q]; linarith [arg_p]
  refine ⟨cutPlane_eq ▸ isOpen_slitPlane, fun z hz => ⟨norm_pos_iff.2 (ne0 z hz), fun θ => ?_⟩,
    fun z hz => ⟨hasFDerivAt_arg hz, norm_D (ne0 z hz)⟩,
    ⟨fun h => ?_, fun h => ?_, hdist, hbig⟩, fun h => ?_, ?_, ?_⟩
  · constructor
    · rintro ⟨hθ, hre, him⟩
      have e : z = ‖z‖ * (cos θ + sin θ * I) := by
        apply Complex.ext
        · simpa [← ofReal_cos, ← ofReal_sin] using hre
        · simpa [← ofReal_cos, ← ofReal_sin] using him
      have := arg_mul_cos_add_sin_mul_I (norm_pos_iff.2 (ne0 z hz)) ⟨hθ.1, hθ.2.le⟩
      rw [← e] at this
      exact this.symm
    · rintro rfl
      refine ⟨⟨neg_pi_lt_arg z, lt_of_le_of_ne (arg_le_pi z) fun h => ?_⟩,
        (norm_mul_cos_arg z).symm, (norm_mul_sin_arg z).symm⟩
      have := arg_eq_pi_iff.1 h
      exact hz ⟨this.2, this.1.le⟩
  · norm_num [p] at h
  · norm_num [q] at h
  · have hmem : (⟨-2, 0⟩ : ℂ) ∈ segment ℝ p q := by
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      apply Complex.ext <;> norm_num [p, q]
    exact h hmem ⟨rfl, by norm_num⟩
  · rintro z ⟨s, t, _, _, hst, rfl⟩ hz
    rw [norm_D (ne0 _ hz)]
    have hre : (s • p + t • q).re = -2 := by
      simp only [add_re, real_smul, mul_re, ofReal_re, ofReal_im, p, q]
      linear_combination (-2) * hst
    have := abs_re_le_norm (s • p + t • q)
    rw [hre] at this
    norm_num at this
    exact one_div_le_one_div_of_le (by norm_num) this
  · rw [hdist, not_le]
    exact lt_of_lt_of_le (by linarith) (le_abs_self _)

end Arche.Developments.TwoAltimeters.Claim2
