import Arche.Lessons.First.W5Exchange.Limits
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option autoImplicit false

namespace Arche.Developments.SyrupAndWater.Claim5

/-!
Certificate for the claim `m5` of `dev.ana.exchange.limits.syrup-and-water`, stated in the section
"A space made of maps".

`LimAt f a L` is the notion of the text: the values `f x` are as close to `L` as one likes for all
`x` in the domain that are close enough to `a`.
-/

open Filter Topology Set
open Arche.Lessons.First.W5Exchange.Limits

/-- To take a limit at a point of the closure of `D` does not increase distances. -/
theorem limit_map {X Y : Type*} [MetricSpace X] [MetricSpace Y] {D : Set X} {a : X}
    (ha : a ∈ closure D) {f g : D → Y} {L M : Y} {r : ℝ} (hf : LimAt f a L) (hg : LimAt g a M)
    (h : ∀ x, dist (f x) (g x) ≤ r) : dist L M ≤ r := by
  have : (comap ((↑) : D → X) (𝓝 a)).NeBot := mem_closure_iff_comap_neBot.1 ha
  exact le_of_tendsto' ((limAt_iff_tendsto.1 hf).dist (limAt_iff_tendsto.1 hg)) h

/-- The claim `m5`. -/
theorem certificate :
    -- limits of maps that are nowhere further apart than `r`
    (∀ (X Y : Type*) [MetricSpace X] [MetricSpace Y] (D : Set X) (a : X), a ∈ closure D →
      ∀ (f g : D → Y) (L M : Y) (r : ℝ), LimAt f a L → LimAt g a M →
      (∀ x, dist (f x) (g x) ≤ r) → dist L M ≤ r) ∧
    -- areas of curves that are nowhere further apart than `r`
    (∀ (f g : ℝ → ℝ) (r : ℝ), ContinuousOn f (Icc 0 1) → ContinuousOn g (Icc 0 1) →
      (∀ x ∈ Icc (0 : ℝ) 1, |f x - g x| ≤ r) →
      |(∫ x in (0 : ℝ)..1, f x) - ∫ x in (0 : ℝ)..1, g x| ≤ r) ∧
    -- the waves converge uniformly to 0 on the line
    TendstoUniformly (fun (n : ℕ) (x : ℝ) => 1 / (n : ℝ) * Real.sin ((n : ℝ) ^ 2 * x))
      (fun _ => 0) atTop ∧
    -- and their slope at 0 is `n`
    ∀ n : ℕ, 1 ≤ n →
      HasDerivAt (fun x : ℝ => 1 / (n : ℝ) * Real.sin ((n : ℝ) ^ 2 * x)) n 0 := by
  refine ⟨fun X Y _ _ D a ha f g L M r hf hg h => limit_map ha hf hg h, ?_, ?_, ?_⟩
  · intro f g r hf hg h
    have i (u : ℝ → ℝ) (hu : ContinuousOn u (Icc 0 1)) :
        IntervalIntegrable u MeasureTheory.volume 0 1 :=
      ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le zero_le_one])
    rw [← intervalIntegral.integral_sub (i f hf) (i g hg)]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := r)
      (f := fun x => f x - g x) fun x hx => by
        rw [uIoc_of_le zero_le_one] at hx
        exact h x ⟨hx.1.le, hx.2⟩
    simpa using this
  · refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
    filter_upwards [(tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).eventually (gt_mem_nhds hε)]
      with n hn x
    have p : (0 : ℝ) ≤ 1 / n := by positivity
    rw [dist_comm, Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg p]
    exact (mul_le_of_le_one_right p (Real.abs_sin_le_one _)).trans_lt hn
  · intro n hn
    have p : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have h := (((hasDerivAt_id (0 : ℝ)).const_mul ((n : ℝ) ^ 2)).sin).const_mul (1 / (n : ℝ))
    refine h.congr_deriv ?_
    simp only [id, mul_zero, Real.cos_zero]
    field_simp

end Arche.Developments.SyrupAndWater.Claim5
