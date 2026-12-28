import Mathlib

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsDevAnaPiecesBestRopeWithOneCorner1.Spring
noncomputable section

open intervalIntegral Real

/-- Weak equation against the unit tent, which spans the test space. -/
def equation (h : ℝ) :=
  h * ((∫ _x in (0:ℝ)..1/2, (2:ℝ)^2) + (∫ _x in (1/2:ℝ)..1, (-2:ℝ)^2) +
    (∫ x in (0:ℝ)..1/2, (2*x)^2) + (∫ x in (1/2:ℝ)..1, (2*(1-x))^2)) =
    (∫ x in (0:ℝ)..1/2, 2*x) + (∫ x in (1/2:ℝ)..1, 2*(1-x))

lemma solve (h : ℝ) : equation h ↔ h = 3/26 := by
  have b : (∫ x in (1/2:ℝ)..1, (2*(1-x))^2) = 1/6 := by
    have d (x : ℝ) : HasDerivAt (fun t : ℝ => -4*(1-t)^3/3) ((2*(1-x))^2) x := by
      convert ((((hasDerivAt_id' x).const_sub 1).pow 3).const_mul (-4)).div_const 3 using 1
      ring
    rw [integral_eq_sub_of_hasDerivAt (fun x _ => d x)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    norm_num
  rw [equation,b,integral_const_mul 2 (fun x : ℝ => x),integral_id,
    integral_const_mul 2 (fun x : ℝ => 1-x),
    integral_sub (continuous_const.intervalIntegrable _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),integral_id]
  simp only [mul_pow,integral_const_mul,integral_pow,integral_const,
    smul_eq_mul]
  push_cast
  constructor <;> intro H <;> linarith

def u (x : ℝ) := 1 - cosh (x-1/2)/cosh (1/2)
def slope (x : ℝ) := -(sinh (x-1/2)/cosh (1/2))

lemma strict : 1 - 1/cosh (1/2) < 3/26 := by
  have a := Real.exp_bound (x := 1/2) (by norm_num) (n:=7) (by decide)
  have b := Real.exp_bound (x := -(1/2)) (by norm_num) (n:=7) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at a b
  rw [sub_lt_comm,lt_div_iff₀ (cosh_pos _),cosh_eq]
  linarith [(abs_le.mp a).2,(abs_le.mp b).2]

set_option maxHeartbeats 600000 in
theorem certificate :
    (∀ h, equation h ↔ h = 3/26) ∧
    u 0 = 0 ∧ u 1 = 0 ∧
    (∀ x, HasDerivAt u (slope x) x ∧ HasDerivAt slope (u x - 1) x) ∧
    u (1/2) = 1 - 1 / cosh (1/2) ∧ u (1/2) < 3/26 := by
  have h := (cosh_pos (1/2)).ne'
  refine ⟨solve, by rw [u,zero_sub,cosh_neg,div_self h,sub_self],
    by rw [u,show (1:ℝ)-1/2=1/2 by norm_num,div_self h,sub_self],?_,
    by simp [u],by simpa [u] using strict⟩
  intro x
  have d := (hasDerivAt_id' x).sub_const (1/2)
  constructor
  · simpa only [u,slope,mul_one,one_mul] using! (d.cosh.div_const (cosh (1/2))).const_sub 1
  · simpa only [slope,u,mul_one,one_mul,sub_right_comm (1:ℝ) _ 1,sub_self,zero_sub] using! (d.sinh.div_const (cosh (1/2))).neg

end
end Arche.Lessons.Astra.ClaimsDevAnaPiecesBestRopeWithOneCorner1.Spring
