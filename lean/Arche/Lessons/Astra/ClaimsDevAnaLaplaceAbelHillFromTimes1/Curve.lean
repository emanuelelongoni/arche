import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevAnaLaplaceAbelHillFromTimes1.Curve
open Real
noncomputable section
def X (r a : ℝ) := r*(a+sin a)
def Y (r a : ℝ) := r*(1-cos a)
def length (r y : ℝ) := √(8*r*y)

lemma slope {r y : ℝ} (hr : 0 < r) (hy : 0 < y) :
    HasDerivAt (length r) (√(2*r/y)) y ∧ (1 ≤ √(2*r/y) ↔ y ≤ 2*r) := by
  constructor
  · unfold length
    convert! (((hasDerivAt_id' y).const_mul (8*r)).sqrt (by positivity)) using 1
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity), div_pow,mul_pow 2 (Real.sqrt _), Real.sq_sqrt (by positivity)]
    field_simp
    ring
  · rw [Real.le_sqrt (by norm_num) (by positivity),one_pow,le_div_iff₀ hy,one_mul]

theorem certificate {r a : ℝ} (hr : 0 < r) (ha : 0 < a) (hp : a ≤ π) :
    0 < Y r a ∧ Y r a ≤ 2*r ∧
    deriv (X r) a = √(2*r/Y r a-1) * deriv (Y r) a ∧
    ∀ y : ℝ, 0 < y → HasDerivAt (length r) (√(2*r/y)) y ∧
      (1 ≤ √(2*r/y) ↔ y ≤ 2*r) := by
  have hc : cos a < 1 := by simpa using strictAntiOn_cos (show (0:ℝ) ∈ Set.Icc 0 π from ⟨le_rfl,pi_pos.le⟩) ⟨ha.le,hp⟩ ha
  have hs := sin_nonneg_of_nonneg_of_le_pi ha.le hp
  have low := neg_one_le_cos a
  have hy : 0 < Y r a := mul_pos hr (sub_pos.mpr hc)
  have maxy : Y r a ≤ 2*r := by unfold Y; nlinarith
  refine ⟨hy,maxy,?_,fun _ => slope hr⟩
  have dx : HasDerivAt (X r) (r*(1+cos a)) a :=
    ((hasDerivAt_id' a).add (hasDerivAt_sin a)).const_mul r
  have dy : HasDerivAt (Y r) (r*(- -sin a)) a :=
    ((hasDerivAt_cos a).const_sub 1).const_mul r
  rw [dx.deriv,dy.deriv,neg_neg]
  have h : 0 ≤ 2*r/Y r a-1 := sub_nonneg.mpr ((one_le_div hy).mpr maxy)
  have hn : 0 ≤ 1+cos a := by linarith
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow (Real.sqrt _),Real.sq_sqrt h,mul_pow r (sin a),sin_sq]
  field_simp
  unfold Y
  ring
end
end Arche.Lessons.Astra.ClaimsDevAnaLaplaceAbelHillFromTimes1.Curve
