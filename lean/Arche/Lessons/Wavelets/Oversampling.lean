import Arche.Lessons.Wavelets.OversamplingKernel

open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate FourierTransform

namespace Arche.Lessons.Wavelets.Oversampling

noncomputable section
open Complex (I)
open Arche.Lessons.Wavelets.OversamplingKernel

section Waves
variable {l : ℝ} (hl : 1 < l)
include hl

/-! ### Step 2. The waves in the band -/

omit hl in
/-- The window times a wave, in the variable `ξ = l t`. -/
def term (l x : ℝ) : C(ℝ, ℂ) :=
  ⟨fun t => (κ l (l * t) : ℂ) * Complex.exp (2 * π * I * x * (l * t : ℝ)), by
    have := κ_cont (l := l)
    fun_prop⟩

lemma term_far (x t : ℝ) (h : 1 ≤ |t|) : term l x t = 0 := by
  have : κ l (l * t) = 0 := κ_zero (by rw [abs_mul, abs_of_pos (by linarith)]; nlinarith)
  change (κ l (l * t) : ℂ) * _ = 0
  rw [this]; simp

/-- Near each point only finitely many terms are different from zero. -/
lemma term_sum (x : ℝ) (C : TopologicalSpace.Compacts ℝ) :
    Summable fun n : ℤ => ‖((term l x).comp (ContinuousMap.addRight (n:ℝ))).restrict C‖ := by
  obtain ⟨R, hR⟩ := C.isCompact.isBounded.subset_closedBall 0
  apply summable_of_hasFiniteSupport
  refine (finite_Icc (-⌈R+1⌉) ⌈R+1⌉).subset fun n hn => ?_
  by_contra hc
  apply hn
  rw [norm_eq_zero]
  ext ⟨t, ht⟩
  apply term_far hl
  have t1 : |t| ≤ R := by simpa using hR ht
  have n1 : R + 1 ≤ |(n:ℝ)| := by
    have : ⌈R+1⌉ < |n| := by
      by_contra h
      exact hc (abs_le.mp (not_lt.mp h))
    have h' : ((⌈R+1⌉ : ℤ) : ℝ) < |(n:ℝ)| := by exact_mod_cast this
    exact (Int.le_ceil _).trans h'.le
  have a := abs_sub_abs_le_abs_sub (n:ℝ) (-t)
  rw [abs_neg, sub_neg_eq_add, add_comm] at a
  change 1 ≤ |t + n|
  linarith

/-- The Fourier coefficients. -/
lemma term_hat (x : ℝ) (n : ℤ) : 𝓕 (term l x : ℝ → ℂ) n = ((1/l * K l (x - n/l) : ℝ) : ℂ) := by
  have lp : 0 < l := by linarith
  have e : 𝓕 (term l x : ℝ → ℂ) n =
      ∫ t : ℝ, (fun ξ : ℝ => (κ l ξ : ℂ) * Complex.exp (2 * π * I * (x - n/l : ℝ) * ξ)) (l * t) := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    congr 1; funext t
    change _ • ((κ l (l * t) : ℂ) * _) = _
    rw [smul_eq_mul, mul_left_comm, ← Complex.exp_add]
    congr 2
    have : (l : ℂ) ≠ 0 := by exact_mod_cast lp.ne'
    push_cast; field_simp; ring
  have m := Measure.integral_comp_mul_left
    (fun ξ : ℝ => (κ l ξ : ℂ) * Complex.exp (2 * π * I * (x - n/l : ℝ) * ξ)) l
  rw [e, m, ← K_eq hl, abs_of_pos (inv_pos.mpr lp), Complex.real_smul]
  push_cast; ring

/-- `e^{2πixξ} = (1/l) ∑ K(x-n/l) e^{2πinξ/l}` for `|ξ| ≤ 1/2`. -/
lemma waves (x : ℝ) {ξ : ℝ} (h : |ξ| ≤ 1/2) :
    HasSum (fun n : ℤ => ((1/l * K l (x - n/l) : ℝ) : ℂ) * Complex.exp (2 * π * I * (n/l : ℝ) * ξ))
      (Complex.exp (2 * π * I * x * ξ)) := by
  have lp : 0 < l := by linarith
  have lc : (l : ℂ) ≠ 0 := by exact_mod_cast lp.ne'
  let q : C(AddCircle (1:ℝ), ℂ) :=
    ⟨((term l x).periodic_tsum_comp_add_zsmul 1).lift, continuous_coinduced_dom.mpr
      (map_continuous _)⟩
  have co (n : ℤ) : AddCircle.fourierCoeff q n = ((1/l * K l (x - n/l) : ℝ) : ℂ) := by
    rw [← term_hat hl]
    exact Real.fourierCoeff_tsum_comp_add (term_sum hl x) n
  have su : Summable (AddCircle.fourierCoeff q) := by
    rw [show AddCircle.fourierCoeff q = _ from funext co]
    refine Summable.of_norm ?_
    refine ((K_sum hl x).1.mul_left (1/l)).congr fun n => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 1/l)]
  have H := AddCircle.hasSum_fourier_series_apply_of_summable su ((ξ/l : ℝ) : AddCircle (1:ℝ))
  have val : q ((ξ/l : ℝ) : AddCircle (1:ℝ)) = Complex.exp (2 * π * I * x * ξ) := by
    have s := ContinuousMap.summable_of_locally_summable_norm (term_sum hl x)
    have s' : Summable fun n : ℤ => (term l x).comp (ContinuousMap.addRight (n • (1:ℝ))) := by
      simpa using s
    change (∑' n : ℤ, (term l x).comp (ContinuousMap.addRight (n • (1:ℝ)))) (ξ/l) = _
    rw [tsum_apply s', tsum_eq_single 0]
    · change (κ l (l * (ξ/l + (0:ℤ) • (1:ℝ))) : ℂ) * Complex.exp (2 * π * I * x *
        (l * (ξ/l + (0:ℤ) • (1:ℝ)) : ℝ)) = _
      rw [zero_smul, add_zero, mul_div_cancel₀ _ lp.ne', κ_one hl h, Complex.ofReal_one, one_mul]
    · intro m hm
      change (κ l (l * (ξ/l + m • (1:ℝ))) : ℂ) * _ = 0
      have : κ l (l * (ξ/l + m • (1:ℝ))) = 0 := by
        apply κ_zero
        have m1 : (1:ℝ) ≤ |(m:ℝ)| := by exact_mod_cast Int.one_le_abs hm
        have a := abs_sub_abs_le_abs_sub (l * m) (-ξ)
        rw [abs_mul, abs_of_pos lp, abs_neg, sub_neg_eq_add] at a
        rw [show l * (ξ/l + m • (1:ℝ)) = l * m + ξ by
          rw [zsmul_eq_mul, mul_one, mul_add, mul_div_cancel₀ _ lp.ne']; ring]
        nlinarith
      rw [this]; simp
  rw [val] at H
  refine H.congr_fun fun n => ?_
  rw [co, smul_eq_mul, AddCircle.fourier_coe_apply]
  congr 2
  push_cast; field_simp

end Waves


/-! ### Step 3 and the theorem -/

/-- The signal with the frequencies `g`. -/
def sig (g : ℝ → ℂ) (x : ℝ) : ℂ := ∫ ξ : ℝ, g ξ * Complex.exp (2 * π * I * x * ξ)

lemma band_int {g : ℝ → ℂ} (hg : MemLp g 2 volume)
    (h0 : ∀ᵐ ξ, ξ ∉ Icc (-1/2 : ℝ) (1/2) → g ξ = 0) : Integrable g := by
  have i : IntegrableOn g (Icc (-1/2 : ℝ) (1/2)) :=
    (hg.locallyIntegrable (by norm_num)).integrableOn_isCompact isCompact_Icc
  refine ((integrable_indicator_iff measurableSet_Icc).mpr i).congr ?_
  filter_upwards [h0] with ξ h
  by_cases hm : ξ ∈ Icc (-1/2 : ℝ) (1/2)
  · rw [indicator_of_mem hm]
  · rw [indicator_of_notMem hm, h hm]

lemma sig_le {g : ℝ → ℂ} (x : ℝ) : ‖sig g x‖ ≤ ∫ ξ, ‖g ξ‖ := by
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  congr 1; funext ξ
  rw [norm_mul, Derivative.wave_unit, mul_one]

/-- Step 3: multiply by `g` and integrate term by term. -/
lemma reconstruct {l : ℝ} (hl : 1 < l) {g : ℝ → ℂ} (hg : Integrable g)
    (h0 : ∀ᵐ ξ, ξ ∉ Icc (-1/2 : ℝ) (1/2) → g ξ = 0) (x : ℝ) :
    HasSum (fun n : ℤ => ((1/l * K l (x - n/l) : ℝ) : ℂ) * sig g (n/l)) (sig g x) := by
  let c : ℤ → ℂ := fun n => ((1/l * K l (x - n/l) : ℝ) : ℂ)
  let E : ℤ → ℝ → ℂ := fun n ξ => g ξ * Complex.exp (2 * π * I * (n/l : ℝ) * ξ)
  have cs : Summable fun n => ‖c n‖ := by
    refine ((K_sum hl x).1.mul_left (1/l)).congr fun n => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (one_div_pos.mpr (by linarith) : 0 < 1/l)]
  have ie (n : ℤ) : Integrable (E n) := by
    refine hg.norm.mono' (hg.aestronglyMeasurable.mul
      (Continuous.aestronglyMeasurable (by fun_prop))) (Eventually.of_forall fun ξ => ?_)
    rw [norm_mul, Derivative.wave_unit, mul_one]
  have H := hasSum_integral_of_summable_integral_norm (F := fun n ξ => c n * E n ξ)
    (fun n => (ie n).const_mul _) (by
      refine (cs.mul_right (∫ ξ, ‖g ξ‖)).congr fun n => ?_
      rw [← integral_const_mul]
      congr 1; funext ξ
      rw [norm_mul, norm_mul, Derivative.wave_unit, mul_one])
  have e1 : (∫ ξ, ∑' n, c n * E n ξ) = sig g x := by
    refine integral_congr_ae ?_
    filter_upwards [h0] with ξ h
    by_cases hm : ξ ∈ Icc (-1/2 : ℝ) (1/2)
    · have w := (waves hl x (ξ := ξ) (abs_le.mpr ⟨by linarith [hm.1], hm.2⟩)).mul_left (g ξ)
      rw [← w.tsum_eq]
      congr 1; funext n
      simp only [c, E]; ring
    · simp [E, h hm]
  rw [e1] at H
  refine H.congr_fun fun n => ?_
  rw [integral_const_mul]
  rfl

/-- ana.wavelets.oversampling.proof. Parts (a) and (b), and the two consequences: errors of at most
`ε` in the samples change the reconstruction by at most `C ε`, and `f` is bounded by its samples. -/
theorem oversampling (l : ℝ) (hl : 1 < l) :
    (∀ g : ℝ → ℂ, MemLp g 2 volume → (∀ᵐ ξ, ξ ∉ Icc (-1/2 : ℝ) (1/2) → g ξ = 0) → ∀ x : ℝ,
      Summable (fun n : ℤ => ‖sig g (n/l) * K l (x - n/l)‖) ∧
      sig g x = 1/l * ∑' n : ℤ, sig g (n/l) * K l (x - n/l)) ∧
    ∃ C : ℝ,
      (∀ e : ℤ → ℂ, BddAbove (range fun n => ‖e n‖) → ∀ x : ℝ,
        Summable (fun n : ℤ => ‖e n * K l (x - n/l)‖) ∧
        ‖1/l * ∑' n : ℤ, e n * K l (x - n/l)‖ ≤ C * ⨆ n, ‖e n‖) ∧
      ∀ g : ℝ → ℂ, MemLp g 2 volume → (∀ᵐ ξ, ξ ∉ Icc (-1/2 : ℝ) (1/2) → g ξ = 0) →
        (∀ (e : ℤ → ℂ) (ε : ℝ), (∀ n, ‖e n‖ ≤ ε) → ∀ x : ℝ,
          ‖1/l * ∑' n : ℤ, (sig g (n/l) + e n) * K l (x - n/l) - sig g x‖ ≤ C * ε) ∧
        ∀ x : ℝ, ‖sig g x‖ ≤ C * ⨆ n : ℤ, ‖sig g (n/l)‖ := by
  have lp : 0 < l := by linarith
  let C := 1/l * ∑' n, bound l n
  have C0 : 0 ≤ C := mul_nonneg (by positivity) (tsum_nonneg (bound_nonneg hl))
  -- a bounded sequence
  have stable (e : ℤ → ℂ) (ε : ℝ) (h : ∀ n, ‖e n‖ ≤ ε) (x : ℝ) :
      Summable (fun n : ℤ => ‖e n * K l (x - n/l)‖) ∧
      ‖1/l * ∑' n : ℤ, e n * K l (x - n/l)‖ ≤ C * ε := by
    have e0 : 0 ≤ ε := (norm_nonneg _).trans (h 0)
    obtain ⟨s, b⟩ := K_sum hl x
    have m (n : ℤ) : ‖e n * K l (x - n/l)‖ ≤ ε * |K l (x - n/l)| := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (h n) (abs_nonneg _)
    refine ⟨(s.mul_left ε).of_nonneg_of_le (fun _ => norm_nonneg _) m, ?_⟩
    have t := tsum_of_norm_bounded (s.mul_left ε).hasSum m
    rw [tsum_mul_left] at t
    have nl : ‖(1/l : ℂ)‖ = 1/l := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
    rw [norm_mul, nl]
    calc 1/l * ‖∑' n : ℤ, e n * K l (x - n/l)‖ ≤ 1/l * (ε * ∑' n, bound l n) := by
          gcongr; exact t.trans (by gcongr)
      _ = C * ε := by simp only [C]; ring
  have recon (g : ℝ → ℂ) (hg : MemLp g 2 volume)
      (h0 : ∀ᵐ ξ, ξ ∉ Icc (-1/2 : ℝ) (1/2) → g ξ = 0) (x : ℝ) :
      Summable (fun n : ℤ => ‖sig g (n/l) * K l (x - n/l)‖) ∧
      sig g x = 1/l * ∑' n : ℤ, sig g (n/l) * K l (x - n/l) := by
    refine ⟨(stable (fun n => sig g (n/l)) _ (fun n => sig_le _) x).1, ?_⟩
    rw [← (reconstruct hl (band_int hg h0) h0 x).tsum_eq, ← tsum_mul_left]
    congr 1; funext n
    push_cast; ring
  refine ⟨recon, C, fun e he x => stable e _ (fun n => le_ciSup he n) x, fun g hg h0 => ⟨?_, ?_⟩⟩
  · intro e ε h x
    obtain ⟨s1, r1⟩ := recon g hg h0 x
    obtain ⟨s2, b2⟩ := stable e ε h x
    have a : (∑' n : ℤ, (sig g (n/l) + e n) * K l (x - n/l)) =
        (∑' n : ℤ, sig g (n/l) * K l (x - n/l)) + ∑' n : ℤ, e n * K l (x - n/l) := by
      rw [← s1.of_norm.tsum_add s2.of_norm]
      congr 1; funext n; ring
    rw [a, mul_add, ← r1, add_sub_cancel_left]
    exact b2
  · intro x
    rw [(recon g hg h0 x).2]
    refine (stable (fun n => sig g (n/l)) _ (fun n => le_ciSup (f := fun n : ℤ => ‖sig g (n/l)‖)
      ⟨∫ ξ, ‖g ξ‖, ?_⟩ n) x).2
    rintro _ ⟨n, rfl⟩
    exact sig_le _

end
end Arche.Lessons.Wavelets.Oversampling
