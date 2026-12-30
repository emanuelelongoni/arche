import Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe1.Surface

/-! Polynomial approximations to a closed cap, with a bound uniform in the degree. -/

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe1.Ramps

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology ENNReal

set_option maxHeartbeats 600000

open Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe1.Shared
open Polynomial Arche.Lessons.Approximation.Legendre


def ramp (c : ℝ) (n : ℕ) (t : ℝ) := min 1 (max 0 (1 - (c-t)*n))

lemma bound (c : ℝ) (n : ℕ) (t : ℝ) : 0 ≤ ramp c n t ∧ ramp c n t ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

lemma cover (c : ℝ) : ∃ p : ℕ → ℝ[X], ∀ t ∈ Icc (-1 : ℝ) 1,
    (∀ n, |(p n).eval t| ≤ 2) ∧ Tendsto (fun n => (p n).eval t) atTop
      (𝓝 (if c ≤ t then (1:ℝ) else 0)) := by
  have hc (n : ℕ) : Continuous (ramp c n) := by unfold ramp; fun_prop
  choose p hp using fun n => exists_polynomial_near_of_continuousOn (-1) 1 (ramp c n)
    (hc n).continuousOn (1/(n+1:ℝ)) (by positivity)
  refine ⟨p, fun t ht => ⟨fun n => ?_, ?_⟩⟩
  · have hn : (1:ℝ)/(n+1:ℝ) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by simp)
    obtain ⟨a,b⟩ := abs_lt.mp (hp n t ht)
    obtain ⟨d,e⟩ := bound c n t
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have tend : Tendsto (fun n : ℕ => (p n).eval t - ramp c n t) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      simp only [Real.norm_eq_abs]
      exact squeeze_zero (fun n => abs_nonneg _) (fun n => (hp n t ht).le)
        tendsto_one_div_add_atTop_nhds_zero_nat
    have r : Tendsto (fun n => ramp c n t) atTop (𝓝 (if c ≤ t then 1 else 0)) := by
      apply tendsto_const_nhds.congr'
      by_cases h : c ≤ t
      · filter_upwards with n
        have hn : 1 ≤ 1 - (c-t)*(n:ℝ) :=
          by linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (Nat.cast_nonneg (α := ℝ) n)]
        exact (ite_eq_left h).trans (min_eq_left (hn.trans (le_max_right _ _))).symm
      · have ht' : 0 < c-t := by linarith
        filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/(c-t)))]
          with n hn
        have hm : 1 - (c-t)*(n:ℝ) ≤ 0 := sub_nonpos.mpr ((div_le_iff₀' ht').mp hn)
        simp [ramp,h,max_eq_left hm]
    simpa using tend.add r

theorem closed {f : S → ℂ} (hf : Continuous f) (a : S) (c : ℝ)
    (h : ∀ q : ℝ[X], (∫ x, f x * ((q.eval (height a x) : ℝ) : ℂ) ∂σ) = 0) :
    (∫ x in cap a c, f x ∂σ) = 0 := by
  obtain ⟨p,hp⟩ := cover c
  let F (n : ℕ) (x : S) := f x * (((p n).eval (height a x) : ℝ) : ℂ)
  have hc (n : ℕ) : Continuous (F n) :=
    hf.mul (Complex.continuous_ofReal.comp ((p n).continuous.comp (height_cont a)))
  have he : Tendsto (fun n => ∫ x, F n x ∂σ) atTop (𝓝 (∫ x, (cap a c).indicator f x ∂σ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖ * 2)
      (fun n => (hc n).aestronglyMeasurable) ((Surface.finite hf).norm.mul_const 2)
      (fun n => .of_forall fun x => ?_) (.of_forall fun x => ?_)
    · unfold F
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left ((hp _ (height_mem a x)).1 n) (norm_nonneg _)
    · have hlim := (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (hp _ (height_mem a x)).2).const_mul (f x)
      by_cases hx : c ≤ height a x <;>
        simpa [F, cap, Set.indicator, hx, Function.comp_def] using hlim
  have hn : ∀ n, (∫ x, F n x ∂σ) = 0 := fun n => h (p n)
  simp_rw [hn] at he
  rw [← integral_indicator (measurable_cap a c)]
  exact tendsto_nhds_unique he tendsto_const_nhds

end Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe1.Ramps
