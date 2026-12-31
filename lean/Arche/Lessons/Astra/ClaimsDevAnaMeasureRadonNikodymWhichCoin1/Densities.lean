import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevAnaMeasureRadonNikodymWhichCoin1.Densities

open _root_.MeasureTheory Set
open scoped ENNReal NNReal
variable {X : Type*} [MeasurableSpace X] (μ ν : Measure X)

theorem recover [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (u : X → ℝ≥0∞) (hu : Measurable u) (ub : ∀ x, u x ≤ 1)
    (eq : ∀ A, MeasurableSet A → ν A = ∫⁻ x in A, u x ∂(μ+ν)) :
    μ {x | u x = 1} = 0 ∧ ∀ A, MeasurableSet A → Disjoint A {x | u x = 1} →
      ν A = ∫⁻ x in A, u x / (1-u x) ∂μ := by
  let ρ := μ+ν
  let v := fun x => 1-u x
  have hv : Measurable v := measurable_const.sub hu
  have e : ρ.withDensity u = ν := Measure.ext fun A hA =>
    (withDensity_apply u hA).trans (eq A hA).symm
  have ev : ρ.withDensity v = μ := by
    have sum : v+u = 1 := funext fun x => tsub_add_cancel_of_le (ub x)
    have h : ρ.withDensity v + ν = μ + ν := by
      calc
        _ = ρ.withDensity (v+u) := by rw [withDensity_add_left hv,e]
        _ = _ := by rw [sum,withDensity_one]
    apply Measure.ext
    intro A hA
    have a := congrArg (fun m : Measure X => m A) h
    simp only [add_apply] at a
    exact (ENNReal.add_left_inj (measure_ne_top ν A)).mp a
  constructor
  · rw [← ev,withDensity_apply _ (measurableSet_eq_fun hu measurable_const)]
    have z : EqOn v (fun _ => 0) {x | u x = 1} := by
      intro x hx
      simp [v,show u x = 1 from hx]
    rw [setLIntegral_congr_fun (measurableSet_eq_fun hu measurable_const) z]
    simp
  intro A hA d
  rw [eq A hA]
  change (∫⁻ x in A, u x ∂ρ) = ∫⁻ x in A, u x / v x ∂μ
  conv_rhs => rw [← ev,setLIntegral_withDensity_eq_setLIntegral_mul ρ (g := fun x => u x / v x) hv (hu.div hv) hA]
  refine setLIntegral_congr_fun hA fun x hx => ?_
  have lt : u x < 1 := lt_of_le_of_ne (ub x) fun h => Set.disjoint_left.mp d hx h
  exact (ENNReal.mul_div_cancel (show v x ≠ 0 from (tsub_pos_of_lt lt).ne')
    (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)).symm

theorem normalize (h : X → ℝ≥0) (hh : Measurable h)
    (eq : ∀ A, MeasurableSet A → ν A = ∫⁻ x in A, (h x : ℝ≥0∞) ∂μ) :
    Measurable (fun x => h x / (1+h x)) ∧
    ∀ A, MeasurableSet A → ν A = ∫⁻ x in A, ↑(h x / (1+h x)) ∂(μ+ν) := by
  let H : X → ℝ≥0∞ := fun x => h x
  let U := fun x => h x / (1+h x)
  have m : Measurable U := hh.div (measurable_const.add hh)
  have e : μ.withDensity H = ν := Measure.ext fun A hA =>
    (withDensity_apply H hA).trans (eq A hA).symm
  have s : μ.withDensity (1+H) = μ+ν := by
    rw [withDensity_add_right _ hh.coe_nnreal_ennreal,withDensity_one,e]
  refine ⟨m,fun A hA => ?_⟩
  rw [← s,setLIntegral_withDensity_eq_setLIntegral_mul μ (f := 1+H) (g := fun x => ↑(h x / (1+h x)))
    ((measurable_one).add hh.coe_nnreal_ennreal) m.coe_nnreal_ennreal hA,eq A hA]
  refine setLIntegral_congr_fun hA fun x _ => ?_
  change (h x : ℝ≥0∞) = (1 + (h x : ℝ≥0∞)) * ↑(h x / (1+h x))
  rw [← ENNReal.coe_one,← ENNReal.coe_add,← ENNReal.coe_mul,mul_div_cancel₀ _ (by positivity)]
end Arche.Lessons.Astra.ClaimsDevAnaMeasureRadonNikodymWhichCoin1.Densities
