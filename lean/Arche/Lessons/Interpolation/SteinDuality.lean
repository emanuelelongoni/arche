import Arche.Lessons.Interpolation.Defs
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Simple functions and the duality step

The functions that `ana.interpolation.stein` calls simple, and the first step of
`ana.sobolev.riesz-thorin.proof`, which the proof of `ana.interpolation.stein` cites: the norm of
a function is found by testing with simple functions. Auxiliary lemmas for `Stein.lean`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace Arche.Lessons.Interpolation.SteinDuality
open Defs

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}

/-- The complex functions with finitely many values that are `0` outside of a set of finite
measure. -/
def simples (ν : Measure Y) : Submodule ℂ (Y → ℂ) where
  carrier := {f | Measurable f ∧ (range f).Finite ∧ ν (Function.support f) < ∞}
  add_mem' := by
    rintro f g ⟨hf, hf', hf''⟩ ⟨hg, hg', hg''⟩
    refine ⟨hf.add hg, ((hf'.prod hg').image fun z : ℂ × ℂ => z.1 + z.2).subset ?_, ?_⟩
    · rintro _ ⟨x, rfl⟩
      exact ⟨(f x, g x), ⟨mem_range_self x, mem_range_self x⟩, rfl⟩
    · exact (measure_mono (Function.support_add _ _)).trans_lt
        ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨hf'', hg''⟩))
  zero_mem' := ⟨measurable_const, (finite_singleton (0 : ℂ)).subset (by rintro _ ⟨x, rfl⟩; rfl),
    by simp⟩
  smul_mem' := by
    rintro c f ⟨hf, hf', hf''⟩
    refine ⟨hf.const_smul c, (hf'.image fun z => c * z).subset ?_,
      (measure_mono (Function.support_const_smul_subset c f)).trans_lt hf''⟩
    rintro _ ⟨x, rfl⟩
    exact ⟨f x, mem_range_self x, rfl⟩

/-- A bounded measurable `k` that is `0` outside a set of finite measure, on which `G` is bounded,
may be used as a test function: approximate it uniformly by simple functions. -/
lemma test_bounded {G : Y → ℂ} (hG : Measurable G) {q' : ℝ≥0∞} {K : ℝ≥0}
    (h : ∀ h ∈ simples ν, ‖∫ y, G y * h y ∂ν‖ₑ ≤ K * eLpNorm h q' ν)
    {D : Set Y} (hD : MeasurableSet D) (hDf : ν D < ∞) {n : ℝ} (hGD : ∀ y ∈ D, ‖G y‖ ≤ n)
    {k : Y → ℂ} (hk : Measurable k) {C : ℝ} (hC : ∀ y, ‖k y‖ ≤ C) (h0 : ∀ y ∉ D, k y = 0) :
    ‖∫ y, G y * k y ∂ν‖ₑ ≤ K * eLpNorm k q' ν := by
  choose s hs hs' using fun j : ℕ => exists_simple_approx hk hC (ε := 1 / ((j : ℝ) + 1)) (by positivity)
  have hs0 : ∀ j, ∀ y ∉ D, s j y = 0 := fun j y hy => by
    have := hs' j y
    rw [h0 y hy, norm_zero] at this
    exact norm_le_zero_iff.mp this
  have hmem : ∀ j, (s j : Y → ℂ) ∈ simples ν := fun j => ⟨(s j).measurable, (s j).finite_range,
    (measure_mono fun y hy => by by_contra hD'; exact hy (hs0 j y hD')).trans_lt hDf⟩
  have hlim : Tendsto (fun j => ∫ y, G y * s j y ∂ν) atTop (𝓝 (∫ y, G y * k y ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (D.indicator fun _ => |n| * |C|)
      (fun j => (hG.mul (s j).measurable).aestronglyMeasurable)
      ((integrable_indicator_iff hD).mpr (integrableOn_const hDf.ne))
      (fun j => ae_of_all _ fun y => ?_) (ae_of_all _ fun y => ?_)
    · by_cases hy : y ∈ D
      · rw [indicator_of_mem hy, norm_mul]
        exact mul_le_mul ((hGD y hy).trans (le_abs_self _))
          ((hs' j y).trans ((hC y).trans (le_abs_self _))) (norm_nonneg _) (abs_nonneg _)
      · rw [indicator_of_notMem hy, hs0 j y hy, mul_zero, norm_zero]
    · refine Tendsto.const_mul _ (tendsto_iff_norm_sub_tendsto_zero.mpr ?_)
      exact squeeze_zero (fun _ => norm_nonneg _) (fun j => by rw [norm_sub_rev]; exact hs j y)
        tendsto_one_div_add_atTop_nhds_zero_nat
  refine le_of_tendsto' hlim.eNorm fun j => (h _ (hmem j)).trans ?_
  gcongr
  exact eLpNorm_mono (s j).measurable.aestronglyMeasurable (hs' j)

/-- `conj z |z|^(r-1)`, which has the absolute value `|z|^r` for `z ≠ 0`. -/
def twist (r : ℝ) (z : ℂ) : ℂ := (starRingEnd ℂ) z * ((‖z‖ ^ (r - 1) : ℝ) : ℂ)

lemma twist_measurable (r : ℝ) : Measurable (twist r) := by unfold twist; fun_prop

lemma norm_twist (r : ℝ) {z : ℂ} (hz : z ≠ 0) : ‖twist r z‖ = ‖z‖ ^ r := by
  have := norm_pos_iff.mpr hz
  rw [twist, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    Real.rpow_sub_one this.ne']
  field_simp

lemma mul_twist {r : ℝ} (hr : 0 ≤ r) (z : ℂ) : z * twist r z = ((‖z‖ ^ (r + 1) : ℝ) : ℂ) := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [zero_mul, norm_zero, Real.zero_rpow (by linarith : r + 1 ≠ 0), Complex.ofReal_zero]
  have := norm_pos_iff.mpr hz
  rw [twist, ← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul]
  congr 1
  rw [Real.rpow_sub_one this.ne', Real.rpow_add_one this.ne']
  field_simp

/-- Step 1 of `ana.sobolev.riesz-thorin.proof`, where `G` is only assumed to be integrable over
sets of finite measure. -/
lemma norm_le_of_tests [SigmaFinite ν] {G : Y → ℂ} (hG : AEStronglyMeasurable G ν)
    {q q' : ℝ≥0∞} [hqq : q.HolderConjugate q'] {K : ℝ≥0}
    (h : ∀ h ∈ simples ν, ‖∫ y, G y * h y ∂ν‖ₑ ≤ K * eLpNorm h q' ν) : eLpNorm G q ν ≤ K := by
  wlog hGm : Measurable G generalizing G
  · obtain ⟨F, hF, hGF⟩ := id hG
    rw [eLpNorm_congr_ae hGF]
    refine this hF.aestronglyMeasurable (fun k hk => ?_) hF.measurable
    have e : ∫ y, F y * k y ∂ν = ∫ y, G y * k y ∂ν :=
      integral_congr_ae (hGF.mono fun y hy => by beta_reduce; rw [hy])
    rw [e]
    exact h k hk
  -- the sets of finite measure on which `G` is bounded
  let D : ℕ → Set Y := fun n => spanningSets ν n ∩ {y | ‖G y‖ ≤ n}
  have hDm : ∀ n, MeasurableSet (D n) := fun n =>
    (measurableSet_spanningSets ν n).inter (measurableSet_le hGm.norm measurable_const)
  have hDf : ∀ n, ν (D n) < ∞ := fun n =>
    (measure_mono inter_subset_left).trans_lt (measure_spanningSets_lt_top ν n)
  have hmono : Monotone D := fun m n hmn => inter_subset_inter (monotone_spanningSets ν hmn)
    fun y (hy : ‖G y‖ ≤ m) => show ‖G y‖ ≤ n from hy.trans (by exact_mod_cast hmn)
  have hU : ⋃ n, D n = univ := by
    refine eq_univ_of_forall fun y => mem_iUnion.mpr ?_
    obtain ⟨n, hn⟩ := exists_nat_ge ‖G y‖
    exact ⟨max n (spanningSetsIndex ν y), mem_spanningSets_of_index_le ν y (le_max_right _ _),
      hn.trans (by exact_mod_cast le_max_left _ _)⟩
  have hq1 : 1 ≤ q := hqq.one_le
  rcases eq_or_ne q ∞ with rfl | hq
  · -- `q = ∞`: test on a part of `{|G| > K + ε}`
    obtain rfl : q' = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ∞ q').mp rfl
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hae : ∀ᵐ y ∂ν, ‖G y‖ ≤ (K : ℝ) + ε := by
      have hn : ∀ n, ν (D n ∩ {y | (K : ℝ) + ε < ‖G y‖}) = 0 := by
        intro n
        set A := D n ∩ {y | (K : ℝ) + ε < ‖G y‖} with hA
        have hAm : MeasurableSet A := (hDm n).inter (measurableSet_lt measurable_const hGm.norm)
        have hAf : ν A < ∞ := (measure_mono inter_subset_left).trans_lt (hDf n)
        have htm : Measurable fun y => twist 0 (G y) := (twist_measurable 0).comp hGm
        have hk1 : ∀ y, ‖A.indicator (fun y => twist 0 (G y)) y‖ ≤ A.indicator (fun _ => (1 : ℝ)) y := by
          intro y
          by_cases hy : y ∈ A
          · rw [indicator_of_mem hy, indicator_of_mem hy, norm_twist, Real.rpow_zero]
            rintro h0
            have : (K : ℝ) + ε < ‖G y‖ := hy.2
            rw [h0, norm_zero] at this
            linarith [K.coe_nonneg, ε.coe_nonneg]
          · rw [indicator_of_notMem hy, indicator_of_notMem hy, norm_zero]
        have ht := test_bounded hGm h (hDm n) (hDf n) (fun y hy => hy.2)
          (htm.indicator hAm) (C := 1)
          (fun y => (hk1 y).trans (indicator_le_self' (fun _ _ => zero_le_one) y))
          fun y hy => indicator_of_notMem (fun hy' : y ∈ A => hy hy'.1) _
        have h1 : eLpNorm (A.indicator fun y => twist 0 (G y)) 1 ν ≤ ν A := by
          rw [eLpNorm_one_eq_lintegral_eNorm (htm.indicator hAm).aestronglyMeasurable]
          calc _ ≤ ∫⁻ y, A.indicator (fun _ => 1) y ∂ν := lintegral_mono fun y => by
                have := hk1 y
                rw [← ofReal_norm]
                refine (ENNReal.ofReal_le_ofReal this).trans ?_
                by_cases hy : y ∈ A <;> simp [hy]
            _ = ν A := by rw [lintegral_indicator hAm]; simp
        have h2 : ∫ y, G y * A.indicator (fun y => twist 0 (G y)) y ∂ν =
            ((∫ y in A, ‖G y‖ ∂ν : ℝ) : ℂ) := by
          have : ∀ y, G y * A.indicator (fun y => twist 0 (G y)) y =
              A.indicator (fun y => (‖G y‖ : ℂ)) y := fun y => by
            by_cases hy : y ∈ A
            · rw [indicator_of_mem hy, indicator_of_mem hy, mul_twist le_rfl]; simp
            · rw [indicator_of_notMem hy, indicator_of_notMem hy, mul_zero]
          simp only [this]
          rw [integral_indicator hAm]; exact integral_ofReal
        have hGi : IntegrableOn G A ν :=
          Measure.integrableOn_of_bounded hAf.ne hGm.aestronglyMeasurable
            ((ae_restrict_mem hAm).mono fun y hy => hy.1.2)
        rw [h2, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          ofReal_integral_norm_eq_lintegral_eNorm hGi] at ht
        have h3 : ((K + ε : ℝ≥0) : ℝ≥0∞) * ν A ≤ ∫⁻ y in A, ‖G y‖ₑ ∂ν := by
          rw [← setLIntegral_const]
          refine setLIntegral_mono' hAm fun y hy => ?_
          rw [eNorm_eq_nnNorm]
          exact_mod_cast (le_of_lt hy.2 : ((K + ε : ℝ≥0) : ℝ) ≤ ‖G y‖)
        have h4 : ((K : ℝ≥0∞) + ε) * ν A ≤ K * ν A := by
          have := h3.trans (ht.trans (mul_le_mul_right h1 _))
          rwa [ENNReal.coe_add] at this
        by_contra h5
        rw [ENNReal.mul_le_mul_iff_left h5 hAf.ne] at h4
        have : K + ε ≤ K := by exact_mod_cast h4
        exact absurd this (not_le.mpr (lt_add_of_pos_right K hε))
      have hall : ν {y | (K : ℝ) + ε < ‖G y‖} = 0 := by
        rw [← univ_inter {y | (K : ℝ) + ε < ‖G y‖}, ← hU, iUnion_inter]
        exact measure_iUnion_null hn
      rw [ae_iff]; simpa only [not_le] using hall
    refine (eLpNorm_le_of_ae_bound hG hae).trans ?_
    simp only [ENNReal.toReal_top, inv_zero, ENNReal.rpow_zero, one_mul]
    rw [show (K : ℝ) + ε = ((K + ε : ℝ≥0) : ℝ) by push_cast; rfl, ENNReal.ofReal_coe_nnreal,
      ENNReal.coe_add]
  · -- `q < ∞`: test with `conj G |G|^(q-2)`
    set r := q.toReal with hr
    have hr1 : 1 ≤ r := by
      rw [hr, ← ENNReal.toReal_one]; exact ENNReal.toReal_mono hq hq1
    have hr0 : 0 < r := by linarith
    have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
    have hn : ∀ n, ∫⁻ y in D n, ‖G y‖ₑ ^ r ∂ν ≤ (K : ℝ≥0∞) ^ r := by
      intro n
      set I := ∫⁻ y in D n, ‖G y‖ₑ ^ r ∂ν with hI
      have hpow : ∀ y, ‖G y‖ₑ ^ r = ENNReal.ofReal (‖G y‖ ^ r) := fun y => by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr0.le]
      have hIt : I ≠ ∞ := by
        refine ((setLIntegral_mono' (hDm n) (g := fun _ => ENNReal.ofReal ((n : ℝ) ^ r))
          fun y hy => ?_).trans_lt ?_).ne
        · rw [hpow]
          exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) hy.2 hr0.le)
        · rw [setLIntegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hDf n)
      rcases eq_or_ne I 0 with hI0 | hI0
      · rw [hI0]; exact zero_le
      set k : Y → ℂ := (D n).indicator fun y => twist (r - 1) (G y) with hk
      have hkm : Measurable k := ((twist_measurable _).comp hGm).indicator (hDm n)
      have hkn : ∀ y, ‖k y‖ ≤ ‖G y‖ ^ (r - 1) := by
        intro y
        by_cases hy : y ∈ D n
        · rw [hk, indicator_of_mem hy]
          rcases eq_or_ne (G y) 0 with h0 | h0
          · simp only [h0, twist, map_zero, zero_mul, norm_zero]; positivity
          · rw [norm_twist _ h0]
        · rw [hk, indicator_of_notMem hy, norm_zero]; positivity
      have hk0 : ∀ y ∉ D n, k y = 0 := fun y hy => indicator_of_notMem hy _
      have hkb : ∀ y, ‖k y‖ ≤ (n : ℝ) ^ (r - 1) := by
        intro y
        by_cases hy : y ∈ D n
        · exact (hkn y).trans (Real.rpow_le_rpow (norm_nonneg _) hy.2 (by linarith))
        · rw [hk0 y hy, norm_zero]; positivity
      have ht := test_bounded hGm h (hDm n) (hDf n) (fun y hy => hy.2) hkm hkb hk0
      -- the integral is `I`
      have h1 : ‖∫ y, G y * k y ∂ν‖ₑ = I := by
        have : ∀ y, G y * k y = (D n).indicator (fun y => ((‖G y‖ ^ r : ℝ) : ℂ)) y := fun y => by
          by_cases hy : y ∈ D n
          · rw [hk, indicator_of_mem hy, indicator_of_mem hy, mul_twist (by linarith)]; simp
          · rw [hk0 y hy, indicator_of_notMem hy, mul_zero]
        have h2 : ∫ y, G y * k y ∂ν = ((∫ y in D n, ‖G y‖ ^ r ∂ν : ℝ) : ℂ) := by
          simp only [this]
          rw [integral_indicator (hDm n)]; exact integral_ofReal
        have hi : IntegrableOn (fun y => ‖G y‖ ^ r) (D n) ν := by
          refine ⟨(hGm.norm.pow_const r).aestronglyMeasurable, ?_⟩
          rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => by positivity)]
          simp only [← hpow]; exact hIt.lt_top
        rw [h2, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun y => by positivity)]
        simp only [← hpow, hI]
      -- the norm of the test function
      have h2 : eLpNorm k q' ν ≤ I ^ (1 - 1 / r) := by
        have hinv : q'⁻¹.toReal = 1 - 1 / r := by
          have := congrArg ENNReal.toReal hqq.inv_add_inv_eq_one
          rw [ENNReal.toReal_add (by simpa using hq0) (by simpa using hqq.symm.ne_zero),
            ENNReal.toReal_inv, ENNReal.toReal_one, ← hr] at this
          rw [one_div]; linarith
        rcases eq_or_ne q' ∞ with hq' | hq'
        · have hr' : r = 1 := by
            rw [hq', ENNReal.inv_top, ENNReal.toReal_zero] at hinv
            field_simp at hinv; linarith
          rw [hq', hr']
          simp only [div_one, sub_self, ENNReal.rpow_zero]
          refine (eLpNorm_le_of_ae_bound (C := 1) hkm.aestronglyMeasurable (ae_of_all _ fun y => ?_)).trans (by simp)
          have := hkn y
          rwa [hr', sub_self, Real.rpow_zero] at this
        · have hq'0 : q' ≠ 0 := hqq.symm.ne_zero
          have hs0 : 0 < q'.toReal := ENNReal.toReal_pos hq'0 hq'
          rw [ENNReal.toReal_inv] at hinv
          have hrs : (r - 1) * q'.toReal = r := by
            have : r - 1 = r * q'.toReal⁻¹ := by rw [hinv]; field_simp
            rw [this]; field_simp
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq'0 hq' hkm.aestronglyMeasurable, ← hinv,
            one_div]
          refine ENNReal.rpow_le_rpow ?_ (by positivity)
          calc _ ≤ ∫⁻ y, (D n).indicator (fun y => ‖G y‖ₑ ^ r) y ∂ν := by
                refine lintegral_mono fun y => ?_
                by_cases hy : y ∈ D n
                · rw [indicator_of_mem hy, hpow, ← ofReal_norm,
                    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hs0.le]
                  refine ENNReal.ofReal_le_ofReal ?_
                  calc _ ≤ (‖G y‖ ^ (r - 1)) ^ q'.toReal :=
                        Real.rpow_le_rpow (norm_nonneg _) (hkn y) hs0.le
                    _ = _ := by rw [← Real.rpow_mul (norm_nonneg _), hrs]
                · rw [hk0 y hy, indicator_of_notMem hy, eNorm_zero, ENNReal.zero_rpow_of_pos hs0]
            _ = I := lintegral_indicator (hDm n) _
      rw [h1] at ht
      have h3 : I ≤ K * I ^ (1 - 1 / r) := ht.trans (mul_le_mul_right h2 _)
      have h4 : I ^ (1 / r) ≤ K := by
        calc I ^ (1 / r) = I * I ^ (-(1 - 1 / r)) := by
              nth_rewrite 2 [← ENNReal.rpow_one I]
              rw [← ENNReal.rpow_add _ _ hI0 hIt]; congr 1; ring
          _ ≤ K * I ^ (1 - 1 / r) * I ^ (-(1 - 1 / r)) := by gcongr
          _ = K := by rw [mul_assoc, ← ENNReal.rpow_add _ _ hI0 hIt]; simp
      calc I = (I ^ (1 / r)) ^ r := by
            rw [← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne', ENNReal.rpow_one]
        _ ≤ _ := ENNReal.rpow_le_rpow h4 hr0.le
    have hall : ∫⁻ y, ‖G y‖ₑ ^ r ∂ν ≤ (K : ℝ≥0∞) ^ r := by
      rw [← setLIntegral_univ, ← hU, setLIntegral_iUnion_of_directed _ hmono.directed_le]
      exact iSup_le hn
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq hG]
    calc _ ≤ ((K : ℝ≥0∞) ^ r) ^ (1 / r) := ENNReal.rpow_le_rpow hall (by positivity)
      _ = K := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hr0.ne', ENNReal.rpow_one]

end Arche.Lessons.Interpolation.SteinDuality
