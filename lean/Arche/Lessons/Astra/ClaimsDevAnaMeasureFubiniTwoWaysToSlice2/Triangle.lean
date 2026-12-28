import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevAnaMeasureFubiniTwoWaysToSlice2.Triangle
open Set MeasureTheory Real
noncomputable section
def f (y : ℝ) := 9*y*√(1+y^3)
def F (y : ℝ) := 2*(√(1+y^3))^3
def h (x y : ℝ) := if x ≤ y then f y else 0

lemma derivF (y : ℝ) (hy : 0 ≤ y) : HasDerivAt F (y*f y) y := by
  have a := ((hasDerivAt_id' y).pow 3).const_add (1:ℝ)
  have b := ((a.sqrt (by dsimp; positivity)).pow 3).const_mul (2:ℝ)
  convert b using 1
  · rfl
  have t : 0 < √(1+y^3) := by positivity
  unfold f
  dsimp
  field_simp
  ring

theorem certificate :
    (∫ x in (0:ℝ)..2, ∫ y in x..2, f y) =
      (∫ y in (0:ℝ)..2, ∫ _x in (0:ℝ)..y, f y) ∧
    (∫ x in (0:ℝ)..2, ∫ y in x..2, f y) = 52 := by
  let S := Icc (0:ℝ) 2
  have le : (0:ℝ) ≤ 2 := by norm_num
  have it : Integrable (Function.uncurry h) ((volume.restrict S).prod (volume.restrict S)) := by
    have c : Continuous (fun p : ℝ × ℝ => f p.2) := by unfold f; fun_prop
    have i : Integrable (fun p : ℝ × ℝ => f p.2) ((volume.restrict S).prod (volume.restrict S)) := by
      rw [Measure.prod_restrict]
      exact c.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    exact i.indicator (show MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2} from
      measurableSet_le measurable_fst measurable_snd)
  have a : (∫ x in (0:ℝ)..2, ∫ y in x..2, f y) =
      ∫ x in S, ∫ y in S, h x y := by
    rw [intervalIntegral.integral_of_le le,← integral_Icc_eq_integral_Ioc]
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    have e : h x = (Ici x).indicator f := by ext; simp [h,indicator]
    dsimp only
    rw [e,setIntegral_indicator measurableSet_Ici,intervalIntegral.integral_of_le hx.2,
      ← integral_Icc_eq_integral_Ioc,show S ∩ Ici x = Icc x 2 by
        ext y; simp [S]; grind]
  have b : (∫ y in (0:ℝ)..2, ∫ _x in (0:ℝ)..y, f y) =
      ∫ y in S, ∫ x in S, h x y := by
    rw [intervalIntegral.integral_of_le le,← integral_Icc_eq_integral_Ioc]
    apply setIntegral_congr_fun measurableSet_Icc
    intro y hy
    have e : (fun x => h x y) = (Iic y).indicator (fun _ => f y) := by ext; simp [h,indicator]
    dsimp only
    rw [e,setIntegral_indicator measurableSet_Iic,intervalIntegral.integral_of_le hy.1,
      ← integral_Icc_eq_integral_Ioc,show S ∩ Iic y = Icc 0 y by
        ext x; simp [S]; grind]
  rw [a,integral_integral_swap it,← b]
  refine ⟨rfl,?_⟩
  simp_rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F)
    (fun y hy => derivF y (by rw [uIcc_of_le le] at hy; exact hy.1))
    (Continuous.intervalIntegrable (by unfold f; fun_prop) _ _)]
  norm_num [F,show √(9:ℝ) = 3 by norm_num]
end
end Arche.Lessons.Astra.ClaimsDevAnaMeasureFubiniTwoWaysToSlice2.Triangle
