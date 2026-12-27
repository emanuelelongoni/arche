import Mathlib

open Real Set intervalIntegral
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaEndsBasisTurnedRound1.Fourth

def G (x s : ℝ) := min x s * (1 - max x s)

private lemma slice (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    (∫ s in (0:ℝ)..1, (G x s)^2) = x^2*(1-x)^2/3 := by
  have c : Continuous (fun s => (G x s)^2) := by unfold G; fun_prop
  rw [← integral_add_adjacent_intervals (c.intervalIntegrable 0 x)
    (c.intervalIntegrable x 1)]
  have left : (∫ s in (0:ℝ)..x, (G x s)^2) = ∫ s in (0:ℝ)..x, (s * (1-x))^2 := by
    apply integral_congr
    rw [uIcc_of_le hx.1]
    intro s hs
    simp [G,min_eq_right hs.2,max_eq_left hs.2]
  have right : (∫ s in x..1, (G x s)^2) = ∫ s in x..1, (x*(1-s))^2 := by
    apply integral_congr
    rw [uIcc_of_le hx.2]
    intro s hs
    simp [G,min_eq_left hs.1,max_eq_right hs.1]
  rw [left,right,integral_eq_sub_of_hasDerivAt (f := fun s => s^3*(1-x)^2/3),
    integral_eq_sub_of_hasDerivAt (f := fun s => -(1-s)^3*x^2/3)]
  · ring
  · intro s _
    convert! (((((hasDerivAt_id' s).const_sub 1).pow 3).neg).mul_const (x^2)).div_const 3 using 1
    norm_num
    ring
  · exact Continuous.intervalIntegrable (by fun_prop) _ _
  · intro s _
    convert! (((hasDerivAt_id' s).pow 3).mul_const ((1-x)^2)).div_const 3 using 1
    norm_num
    ring
  · exact Continuous.intervalIntegrable (by fun_prop) _ _

private lemma area : (∫ x in (0:ℝ)..1, ∫ s in (0:ℝ)..1, (G x s)^2) = 1/90 := by
  have eq : (∫ x in (0:ℝ)..1, ∫ s in (0:ℝ)..1, (G x s)^2) =
      ∫ x in (0:ℝ)..1, x^2*(1-x)^2/3 := by
    apply integral_congr
    rw [uIcc_of_le zero_le_one]
    exact fun x hx => slice x hx
  rw [eq,integral_eq_sub_of_hasDerivAt (f := fun x => x^3/9-x^4/6+x^5/15)]
  · norm_num
  · intro x _
    have d := hasDerivAt_id' x
    convert! (((d.pow 3).div_const 9).sub ((d.pow 4).div_const 6)).add
      ((d.pow 5).div_const 15) using 1
    norm_num
    ring
  · exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem certificate :
    (∫ x in (0:ℝ)..1, ∫ s in (0:ℝ)..1, (G x s)^2) = 1/90 ∧
    HasSum (fun n : ℕ => 1/(((n:ℝ)+1)*π)^4)
      (∫ x in (0:ℝ)..1, ∫ s in (0:ℝ)..1, (G x s)^2) ∧
    HasSum (fun n : ℕ => 1/((n:ℝ)+1)^4) (π^4/90) := by
  have z : HasSum (fun n : ℕ => 1/((n:ℝ)+1)^4) (π^4/90) := by
    simpa using (hasSum_nat_add_iff' 1).mpr hasSum_zeta_four
  refine ⟨area,?_,z⟩
  rw [area]
  convert! z.div_const (π^4) using 1
  · ext n
    simp only [mul_pow, div_eq_mul_inv, mul_inv_rev]
    ring
  · have h := pi_pos
    field_simp

end Arche.Lessons.Astra.ClaimsDevAnaEndsBasisTurnedRound1.Fourth
