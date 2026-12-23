import Mathlib

open Quaternion Real
namespace Arche.Lessons.Quaternions.TwoTurns
noncomputable section

def I : ℍ := ⟨0,1,0,0⟩
def J : ℍ := ⟨0,0,1,0⟩

def turn (n : ℍ) (t : ℝ) : ℍ := cos t • (1 : ℍ) + sin t • n
def act (q v : ℍ) := q * v * star q

lemma compose (p q v : ℍ) : act (p*q) v = act p (act q v) := by
  simp [act, star_mul, mul_assoc]

lemma unitSq (q : ℍ) : ‖q‖ = 1 ↔ normSq q = 1 := by
  rw [normSq_eq_norm_mul_self]
  constructor
  · intro h; rw [h, one_mul]
  · intro h; nlinarith [norm_nonneg q]

def axis : ℍ := ⟨0,1/√3,1/√3,1/√3⟩

lemma quarter (n : ℍ) : turn n (π/4) = (√2)⁻¹ • (1+n) := by
  have e : √2 / 2 = (√2)⁻¹ := by
    field_simp
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rw [turn, cos_pi_div_four, sin_pi_div_four, e, smul_add]

/-- x.geo.quaternions.two-turns.solution. Angles in turn are half angles. -/
theorem twoTurns :
    axis.re = 0 ∧ ‖axis‖ = 1 ∧
    turn I (π/4) * turn J (π/4) = turn axis (π/3) ∧
    ∀ v, act (turn I (π/4)) (act (turn J (π/4)) v) = act (turn axis (π/3)) v := by
  have prod : turn I (π/4) * turn J (π/4) = (⟨1/2,1/2,1/2,1/2⟩ : ℍ) := by
    rw [quarter,quarter,smul_mul_assoc,mul_smul_comm,smul_smul,
      ← mul_inv,Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    ext <;> norm_num [I,J]
  have axisUnit : ‖axis‖ = 1 := by
    rw [unitSq, normSq_def']
    simp [axis, Real.sq_sqrt]; norm_num
  have readAngle : turn axis (π/3) = (⟨1/2,1/2,1/2,1/2⟩ : ℍ) := by
    ext <;> simp [turn, axis, cos_pi_div_three, sin_pi_div_three] <;> field_simp
  have e := prod.trans readAngle.symm
  exact ⟨rfl, axisUnit, e, fun v => by rw [← compose, e]⟩

end
end Arche.Lessons.Quaternions.TwoTurns