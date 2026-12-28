import Arche.Lessons.Astra.NtExplicit1.Shared

set_option autoImplicit false
namespace Arche.Lessons.Astra.NtExplicit1.Back
noncomputable section

open Set Filter Complex MeasureTheory
open scoped Topology Real
open Arche.Lessons.ExplicitFormula Zeros
open Symmetry hiding M
local notation "ζ" => riemannZeta
local notation "μ₀" => ArithmeticFunction.moebius
set_option maxHeartbeats 800000

open Arche.Lessons.Astra.NtExplicit1.Shared
/- Mellin continuation and reflection adapted from ExplicitFormula.RiemannHypothesis,
with the reciprocal replacing the logarithmic derivative. -/

lemma size (n : ℕ) : ∑ k ∈ Finset.Icc 1 n, ‖coeff k‖ ≤ (n : ℝ) := by
  calc
    _ ≤ ∑ _k ∈ Finset.Icc 1 n, (1 : ℝ) := by
      refine Finset.sum_le_sum fun k _ => ?_
      simpa [coeff] using (show |(μ₀ k : ℝ)| ≤ 1 by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := k))
    _ = _ := by simp

lemma coeM (x : ℝ) : (M x : ℂ) = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, coeff n := by
  simp [M,coeff]

def G (s : ℂ) : ℂ := ∫ u in Ioi (1 : ℝ), (M u : ℂ) * (u : ℂ) ^ (-s - 1)

lemma equation {s : ℂ} (hs : 1 < s.re) : (ζ s)⁻¹ = s * G s := by
  rw [← inverse hs, LSeries_eq_mul_integral' coeff zero_le_one hs, G]
  · simp_rw [coeM,neg_add, sub_eq_add_neg]
  · apply Asymptotics.isBigO_of_le
    intro n
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _),Real.rpow_one,
      Real.norm_of_nonneg (by positivity)]
    exact size n

lemma loc : LocallyIntegrable (fun u : ℝ => (M u : ℂ)) volume := by
  have mono : Monotone (fun u : ℝ => (⌊u⌋₊ : ℝ)) := fun _ _ h => Nat.cast_le.mpr (Nat.floor_mono h)
  have meas : Measurable M :=
    (measurable_of_countable (fun m : ℕ => ∑ n ∈ Finset.Icc 1 m, (μ₀ n : ℝ))).comp measurable_id.nat_floor
  refine mono.locallyIntegrable.mono meas.complex_ofReal.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [coeM,Real.norm_of_nonneg (by positivity)]
  exact (norm_sum_le _ _).trans (size _)

lemma errorIntegral {a C : ℝ} (h : ∀ x, 1 ≤ x → |M x| ≤ C * x ^ a) {s : ℂ} (hs : a < s.re) :
    IntegrableOn (fun u : ℝ => (M u : ℂ) * (u : ℂ) ^ (-s - 1)) (Ioi 1) ∧
      DifferentiableAt ℂ G s := by
  let g : ℝ → ℂ := (Ioi 1).indicator fun u => (M u : ℂ)
  have pt (s : ℂ) : (fun u : ℝ => (u : ℂ) ^ (-s - 1) • g u) =
      (Ioi 1).indicator fun u : ℝ => (M u : ℂ) * (u : ℂ) ^ (-s - 1) := by
    ext u
    by_cases h : u ∈ Ioi (1 : ℝ)
    · simp only [g, indicator_of_mem h, smul_eq_mul]; rw [mul_comm]
    · simp [g, indicator_of_notMem h]
  have e (s : ℂ) : G s = mellin g (-s) := by
    rw [mellin, pt, setIntegral_indicator measurableSet_Ioi,
      inter_eq_right.mpr (Ioi_subset_Ioi zero_le_one), G]
  have loc : LocallyIntegrableOn g (Ioi 0) := by
    refine LocallyIntegrable.locallyIntegrableOn ?_ _
    exact loc.indicator measurableSet_Ioi
  have top : g =O[atTop] (fun u : ℝ => u ^ (-(-a))) := by
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [eventually_ge_atTop 2] with u hu
    have : u ∈ Ioi (1 : ℝ) := by change 1 < u; linarith
    simp only [g, indicator_of_mem this]
    rw [norm_real, Real.norm_eq_abs, neg_neg, Real.norm_of_nonneg (by positivity)]
    exact h u (by linarith)
  have bot : g =O[𝓝[>] 0] (fun u : ℝ => u ^ (-(-s.re - 1))) := by
    refine Asymptotics.IsBigO.of_bound 0 ?_
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (zero_lt_one (α := ℝ)))] with u hu
    have hu' : u ∉ Ioi (1 : ℝ) := fun h => lt_asymm (show u < 1 from hu) h
    simp [g, indicator_of_notMem hu']
  constructor
  · have := mellinConvergent_of_isBigO_rpow (s := -s) loc top (by simpa using hs) bot (by simp)
    rw [MellinConvergent, pt] at this
    have := this.mono_set (Ioi_subset_Ioi (zero_le_one (α := ℝ)))
    exact this.congr_fun (fun u hu => indicator_of_mem hu _) measurableSet_Ioi
  · have d := mellin_differentiableAt_of_isBigO_rpow (s := -s) loc top (by simpa using hs) bot
      (by simp)
    rw [show G = fun s => mellin g (-s) from funext e]
    exact DifferentiableAt.comp (f := fun s : ℂ => -s) s d (by fun_prop)


lemma noZero {a C : ℝ} (ha : a < 1) (h : ∀ x, 1 ≤ x → |M x| ≤ C * x ^ a) {ρ : ℂ}
    (hρ : ρ ∈ strip) (hr : a < ρ.re) : False := by
  let U := {s : ℂ | a < s.re}
  have Uo : IsOpen U := isOpen_lt continuous_const continuous_re
  let P := fun s => s * G s * riemannZeta₁ s - (s-1)
  have Pa : AnalyticOnNhd ℂ P U := by
    have Ga : AnalyticOnNhd ℂ G U := DifferentiableOn.analyticOnNhd
      (fun s hs => (errorIntegral h hs).2.differentiableWithinAt) Uo
    intro s hs
    exact ((analyticAt_id.mul (Ga s hs)).mul (differentiable_riemannZeta₁.analyticAt s)).sub
      (analyticAt_id.sub analyticAt_const)
  have W {s : ℂ} (hs : s ≠ 1) : riemannZeta₁ s = (s-1) * ζ s := by
    rw [riemannZeta_eq_inv_sub_mul hs]
    have := sub_ne_zero.mpr hs
    field_simp
  have right' {s : ℂ} (hs : 1 < s.re) : P s = 0 := by
    have s1 : s ≠ 1 := by rintro rfl; simp at hs
    have z := right hs.le s1
    unfold P
    rw [W s1, ← equation hs]
    field_simp
    ring
  have all : EqOn P 0 U := Pa.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_halfSpace_re_gt a).isPreconnected (z₀ := 2) (by change a < (2 : ℂ).re; simp; linarith)
    (by
      filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
        (show (2 : ℂ) ∈ {b : ℂ | 1 < b.re} by simp)] with s hs using right' hs)
  have r1 : ρ ≠ 1 := by rintro rfl; simpa using hρ.2.2
  have q : P ρ = 0 := all hr
  simp [P,W r1,hρ.1,sub_eq_zero] at q
  exact r1 q.symm

theorem powersToZeros
    (h : ∀ a : ℝ, 1/2 < a → ∃ C : ℝ, ∀ x, 1 ≤ x → |M x| ≤ C * x ^ a) :
    ∀ ρ ∈ strip, ρ.re = 1/2 := by
  have key : ∀ ρ ∈ strip, ρ.re ≤ 1/2 := by
    intro ρ hρ
    by_contra k
    obtain ⟨a, a1, a2⟩ := exists_between (not_le.mp k)
    obtain ⟨C, hC⟩ := h a a1
    exact noZero (a2.trans hρ.2.2) hC hρ a2
  intro ρ hρ
  refine le_antisymm (key ρ hρ) ?_
  have r1 : ρ ≠ 1 := by rintro rfl; simpa using hρ.2.2
  have r0 : ρ ≠ 0 := by rintro rfl; simpa using hρ.2.1
  have z : ζ (1 - ρ) = 0 := by
    have o := orderReflect hρ.2.1 hρ.2.2
    by_contra k
    have a : AnalyticAt ℂ ζ (1 - ρ) := zAnalytic (by simpa using r0)
    rw [a.analyticOrderAt_eq_zero.mpr k] at o
    exact (zAnalytic r1).analyticOrderAt_eq_zero.mp o.symm hρ.1
  have := key (1 - ρ) ⟨z, by simp; exact hρ.2.2, by simp; exact hρ.2.1⟩
  simp at this
  linarith



end
end Arche.Lessons.Astra.NtExplicit1.Back
