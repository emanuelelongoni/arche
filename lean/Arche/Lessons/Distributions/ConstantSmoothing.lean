import Arche.Lessons.Distributions.SmoothingLimits
open Set Filter TopologicalSpace MeasureTheory Metric
open scoped Topology ContDiff
open Arche.Lessons.Distributions.Partial Arche.Lessons.Distributions.TestFunctions
open Arche.Lessons.Distributions.Shared Arche.Lessons.Distributions.Mollifier
open Arche.Lessons.Distributions.Smoothing Arche.Lessons.Distributions.SmoothingLimits
namespace Arche.Lessons.Distributions.ConstantSmoothing

variable {J : Opens ℝ}

/-- With `J` also `J_ε` is an interval. -/
lemma shrink_ordConnected (hJ : (J : Set ℝ).OrdConnected) {ε : ℝ} (hε : 0 < ε) :
    (shrink J ε : Set ℝ).OrdConnected := by
  refine ⟨fun x hx y hy z hz => ⟨hJ.out hx.1 hy.1 hz, fun w hw => ?_⟩⟩
  rw [Real.closedBall_eq_Icc] at hw
  have a : x - ε ∈ (J : Set ℝ) := hx.2 (by simp [abs_of_pos hε])
  have b : y + ε ∈ (J : Set ℝ) := hy.2 (by simp [abs_of_pos hε])
  exact hJ.out a b ⟨by linarith [hw.1, hz.1], by linarith [hw.2, hz.2]⟩

/-- Step 1. If `T' = 0`, each `T_ε` is constant on the interval `J_ε`, because
`T_ε' = (T')_ε = 0`. -/
theorem exists_const (hJ : (J : Set ℝ).OrdConnected) {T : Distr J} (hT : dD 0 T = 0) {ρ : ℝ → ℂ}
    (hs : ContDiff ℝ ∞ ρ) (hz : ∀ x, 1 ≤ ‖x‖ → ρ x = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℂ, ∀ x ∈ shrink J ε, smooth T ρ ε x = c := by
  rcases (shrink J ε : Set ℝ).eq_empty_or_nonempty with h | ⟨a, ha⟩
  · exact ⟨0, fun x hx => absurd (show x ∈ (shrink J ε : Set ℝ) from hx) (by simp [h])⟩
  have hd := (average_smoothOn T (scale_small hs hz hε)).differentiableOn (by simp)
  refine ⟨smooth T ρ ε a, fun x hx => (shrink J ε).isOpen.is_const_of_deriv_eq_zero
    (shrink_ordConnected hJ hε).isPreconnected hd (fun y hy => ?_) hx ha⟩
  have h1 := pd_average T (scale_small hs hz hε) 0 hy
  rw [pd_line, hT, average_eq _ (scale_small hs hz hε) hy] at h1
  exact h1

/-- `ana.distributions.constant.proof-by-smoothing`. Let `J ⊆ ℝ` be an open interval, bounded or
not. If `T` is a distribution on `J` with `T' = 0`, there is a constant `c` with `T(φ) = c ∫_J φ`. This
is part (a) of `ana.distributions.constant`, proved by smoothing. -/
theorem constant_a (J : Opens ℝ) (hJ : (J : Set ℝ).OrdConnected) (T : Distr J) (hT : dD 0 T = 0) :
    ∃ c : ℂ, ∀ φ : Test J, T φ = c * ∫ x in J, φ x := by
  rcases (J : Set ℝ).eq_empty_or_nonempty with hE | hne
  · refine ⟨0, fun φ => ?_⟩
    have : φ = 0 := Test.ext fun x => φ.zero_off x (by simp [hE])
    rw [this, map_zero, zero_mul]
  obtain ⟨r, -, hev, hs, hz, h1⟩ := exists_rho (E := ℝ)
  have hev' (x : ℝ) : (r (-x) : ℂ) = r x := by rw [hev]
  have hc (ε : ℝ) : ∃ c : ℂ, 0 < ε → ∀ x ∈ shrink J ε, smooth T (fun x => (r x : ℂ)) ε x = c := by
    by_cases hε : 0 < ε
    · obtain ⟨c, h⟩ := exists_const hJ hT hs hz hε; exact ⟨c, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hε⟩
  choose c hc using hc
  -- `c_ε ∫ φ = ∫ T_ε φ → T(φ)` for each `φ`.
  have lim (φ : Test J) : Tendsto (fun ε => c ε * ∫ x in J, φ x) (𝓝[>] (0 : ℝ)) (𝓝 (T φ)) := by
    refine (tendsto_smooth T hs hz hev' h1 φ).congr' ?_
    filter_upwards [eventually_support φ, self_mem_nhdsWithin] with ε h hε
    rw [setIntegral_congr_fun (shrink J ε).isOpen.measurableSet
      (fun x hx => by simp only [hc ε hε x hx] : EqOn _ (fun x => c ε * φ x) _),
      integral_const_mul, setIntegral_eq_integral_of_forall_compl_eq_zero φ.zero_off,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
        image_eq_zero_of_notMem_tsupport fun H => hx (h H)]
  -- Step 2. For a test function `χ` with `∫ χ = 1` this says `c_ε → T(χ)`.
  obtain ⟨χ, hχ⟩ := exists_test_one hne
  have hχ' : ∫ x in J, χ x = 1 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero χ.zero_off, hχ]
  have lim1 : Tendsto c (𝓝[>] (0 : ℝ)) (𝓝 (T χ)) := by simpa [hχ'] using lim χ
  exact ⟨T χ, fun φ => tendsto_nhds_unique (lim φ) (lim1.mul_const _)⟩

end Arche.Lessons.Distributions.ConstantSmoothing
