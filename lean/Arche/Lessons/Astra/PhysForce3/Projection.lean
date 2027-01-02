import Mathlib

namespace Arche.Lessons.Astra.PhysForce3.Projection
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Coordinates relative to the centre of the ball. -/
theorem endpoints (A B : E) (hne : A ≠ B) :
    ∃ (M u : E) (l : ℝ), ‖u‖ = 1 ∧ 0 < l ∧ M + l • u = A ∧ M - l • u = B := by
  let d := (2:ℝ)⁻¹ • (A-B)
  have hd : 0 < ‖d‖ := norm_pos_iff.mpr
    (smul_ne_zero (by norm_num : (2:ℝ)⁻¹ ≠ 0) (sub_ne_zero.mpr hne))
  refine ⟨(2:ℝ)⁻¹ • (A+B), ‖d‖⁻¹ • d, ‖d‖, ?_, hd, ?_, ?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ hd.ne']
  · rw [smul_inv_smul₀ hd.ne']
    unfold d
    module
  · rw [smul_inv_smul₀ hd.ne']
    unfold d
    module

def gravity (g R : ℝ) (p : E) := (g/R) • (-p)

/-- The wall can exert any normal reaction without affecting the tangential
acceleration. Taking x=0 gives the foot of the perpendicular. -/
theorem chord (M u : E) (l R g : ℝ) (hu : ‖u‖ = 1) (hl : 0 < l)
    (ha : ‖M + l • u‖ = R) (hb : ‖M - l • u‖ = R) :
    ⟪M,u⟫ = 0 ∧ ‖M‖^2 + l^2 = R^2 ∧ l ≤ R ∧ (M = 0 ↔ l = R) ∧
    (∀ x : ℝ, ‖M + x • u‖ ≤ R ↔ |x| ≤ l) ∧
    (∀ x : ℝ, ⟪gravity g R (M + x • u),u⟫ = -(g/R)*x) ∧
    (∀ x a : ℝ, ∀ wall : E, ⟪wall,u⟫ = 0 →
      a • u = gravity g R (M + x • u) + wall → a = -(g/R)*x) ∧
    (0 ≤ g → ∀ p : E, ‖gravity g R p‖ = g * ‖p‖ / R) := by
  have hp : 0 ≤ R := ha ▸ norm_nonneg _
  have plus (x : ℝ) : ‖M + x • u‖^2 = ‖M‖^2 + 2*(x*⟪M,u⟫) + x^2 := by
    rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,hu,mul_one,sq_abs]
  have a := plus l
  have b := plus (-l)
  rw [ha] at a
  rw [neg_smul,← sub_eq_add_neg,hb] at b
  have ort : ⟪M,u⟫ = 0 := (mul_eq_zero.mp (show l*⟪M,u⟫ = 0 by linarith)).resolve_left hl.ne'
  have length : ‖M‖^2 + l^2 = R^2 := by simpa [ort] using a.symm
  have tang (x : ℝ) : ⟪gravity g R (M + x • u),u⟫ = -(g/R)*x := by
    rw [gravity,real_inner_smul_left,inner_neg_left,inner_add_left,ort,real_inner_smul_left,
        real_inner_self_eq_norm_sq,hu]
    ring
  refine ⟨ort,length,by nlinarith [sq_nonneg ‖M‖],?_,?_,tang,?_,?_⟩
  · constructor
    · intro h
      rw [h,norm_zero] at length
      nlinarith
    · intro h
      exact norm_eq_zero.mp (by rw [h] at length; nlinarith)
  · intro x
    rw [← sq_le_sq₀ (norm_nonneg _) hp, plus,ort,← length,
      ← sq_le_sq₀ (abs_nonneg _) hl.le,sq_abs]
    constructor <;> intro h <;> linarith
  · intro x acc wall hw e
    have c := congrArg (fun v : E => ⟪v,u⟫) e
    simpa only [real_inner_smul_left,real_inner_self_eq_norm_sq,hu,one_pow,mul_one,
      inner_add_left,hw,add_zero,tang] using c
  · intro hg p
    rw [gravity,norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hg hp),norm_neg]
    ring

end
end Arche.Lessons.Astra.PhysForce3.Projection
