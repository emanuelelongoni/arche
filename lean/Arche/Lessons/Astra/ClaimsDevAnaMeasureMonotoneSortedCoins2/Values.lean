import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevAnaMeasureMonotoneSortedCoins2.Values
open MeasureTheory Set
open scoped ENNReal
open scoped Classical

abbrev unit : Set ℝ := Icc 0 1

private lemma eqn {x y : ℝ≥0∞} (hy : y ≠ 0) (ht : y ≠ ∞) (h : x.toReal = y.toReal) : x = y := by
  simpa [ht,hy] using (ENNReal.toReal_eq_toReal_iff _ _).mp h

noncomputable def steps (x : ℝ) : ℝ≥0∞ := if x = 1 then 0 else ⌊5*x⌋₊

private lemma part (a b : ℝ) (i : ℕ) (ha : 5*a = i) (hb : 5*b = i+1) (h : b ≤ 1) :
    (∫⁻ x in Ico a b, steps x) = i * ENNReal.ofReal (b - a) := by
  have he : EqOn steps (fun _ => (i : ℝ≥0∞)) (Ico a b) := by
    intro x hx
    have hh : ⌊5*x⌋₊ = i := (Nat.floor_eq_iff (by linarith [hx.1, Nat.cast_nonneg (α := ℝ) i])).mpr
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    simp [steps, (hx.2.trans_le h).ne, hh]
  rw [setLIntegral_congr_fun measurableSet_Ico he, setLIntegral_const, Real.volume_Ico]

private lemma split (a b : ℝ) (ha : 0 ≤ a) (hb : a ≤ b) :
    (∫⁻ x in Ico 0 b, steps x) =
      (∫⁻ x in Ico 0 a, steps x) + (∫⁻ x in Ico a b, steps x) := by
  rw [← Ico_union_Ico_eq_Ico ha hb]
  exact lintegral_union measurableSet_Ico (disjoint_left.mpr fun _ l r => l.2.not_ge r.1)

theorem steps_integral : (∫⁻ x in unit, steps x) = 2 := by
  unfold unit
  rw [← Measure.restrict_congr_set Ico_ae_eq_Icc,
    split (4/5) 1 (by norm_num) (by norm_num), split (3/5) _ (by norm_num) (by norm_num),
    split (2/5) _ (by norm_num) (by norm_num), split (1/5) _ (by norm_num) (by norm_num),
    part _ _ 0 (by norm_num) (by norm_num) (by norm_num),
    part _ _ 1 (by norm_num) (by norm_num) (by norm_num),
    part _ _ 2 (by norm_num) (by norm_num) (by norm_num),
    part _ _ 3 (by norm_num) (by norm_num) (by norm_num),
    part _ _ 4 (by norm_num) (by norm_num) (by norm_num)]
  apply eqn (by norm_num) (by norm_num)
  repeat rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num

private theorem pieces (S : Set ℝ) (hs : S ⊆ unit) (hm : NullMeasurableSet S volume)
    (f : ℝ → ℝ≥0∞) (c : ℝ≥0∞) (h : ∀ x ∈ unit \ S, f x = c) :
    (∫⁻ x in unit, f x) = c * (1 - volume S) + (∫⁻ x in S, f x) := by
  have hu : volume unit = 1 := by simp [unit]
  have hf : volume S ≠ ∞ := ((measure_mono hs).trans_lt (by simp [hu])).ne
  calc
    _ = ∫⁻ x in (unit \ S) ∪ S, f x := by rw [sdiff_union_of_subset hs]
    _ = _ := by
      have he : EqOn f (fun _ => c) (unit \ S) := fun {x} hx => h x hx
      rw [Measure.restrict_union₀ disjoint_sdiff_left.aedisjoint hm, lintegral_add_measure,
        setLIntegral_congr_fun₀ ((show MeasurableSet unit from measurableSet_Icc).nullMeasurableSet.diff hm) he, setLIntegral_const,
        measure_sdiff hs hm hf, hu]

private lemma two_values (S : Set ℝ) (hs : S ⊆ unit) (hm : NullMeasurableSet S volume)
    (a b : ℝ≥0∞) :
    (∫⁻ x in unit, if x ∈ S then a else b) = b * (1 - volume S) + a * volume S := by
  have he : EqOn (fun x => if x ∈ S then a else b) (fun _ => a) S :=
    fun {x} hx => ite_eq_left hx
  rw [pieces S hs hm _ b (fun x hx => ite_eq_right hx.2), setLIntegral_congr_fun₀ hm he, setLIntegral_const]

noncomputable def levels (S : ℕ → Set ℝ) (x : ℝ) : ℝ≥0∞ :=
  if h : ∃ n, x ∈ S n then 2^(h.choose+1) else 9/2

theorem levels_integral (S : ℕ → Set ℝ) (hs : ∀ n, S n ⊆ unit)
    (hm : ∀ n, NullMeasurableSet (S n) volume) (hd : Pairwise (Function.onFun Disjoint S))
    (hv : ∀ n, volume (S n) = 1/4^(n+1)) :
    (∫⁻ x in unit, levels S x) = 4 := by
  have he (n : ℕ) : EqOn (levels S) (fun _ => 2^(n+1)) (S n) := by
    intro x hx
    have h : ∃ i, x ∈ S i := ⟨n,hx⟩
    have e : h.choose = n := by
      by_contra hn
      exact disjoint_left.mp (hd hn) h.choose_spec hx
    simp [levels,h,e]
  have hv' (n : ℕ) : volume (S n) = (4⁻¹ : ℝ≥0∞)^(n+1) := by
    rw [hv, one_div, ENNReal.inv_pow]
  have hu : volume (⋃ n, S n) = 1/3 := by
    rw [measure_iUnion₀ hd.aedisjoint hm]
    simp_rw [hv']
    rw [ENNReal.tsum_geometric_add_one]
    apply eqn (by norm_num) (by finiteness)
    norm_num [ENNReal.toReal_sub_of_le (by norm_num : (4⁻¹ : ℝ≥0∞) ≤ 1) (by simp)]
  have hi (n : ℕ) : (∫⁻ x in S n, levels S x) = (2⁻¹ : ℝ≥0∞)^(n+1) := by
    rw [setLIntegral_congr_fun₀ (hm n) (he n), setLIntegral_const, hv', ← mul_pow]
    have two : (2 : ℝ≥0∞) * 4⁻¹ = 2⁻¹ := by
      apply eqn (by norm_num) (by finiteness)
      norm_num
    rw [two]
  rw [pieces _ (iUnion_subset hs) (NullMeasurableSet.iUnion hm) _ (9/2)
    (fun x hx => dite_eq_right (mt mem_iUnion.mpr hx.2)), hu, lintegral_iUnion₀ hm hd.aedisjoint]
  simp_rw [hi]
  rw [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv]
  apply eqn (by norm_num) (by norm_num)
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num [ENNReal.toReal_sub_of_le (by norm_num : (3⁻¹ : ℝ≥0∞) ≤ 1) (by simp)]

/-- The nonnegative Lebesgue integrals. In the last part index n stands for level n+1. -/
theorem value_times_size :
    (∫⁻ x in unit, steps x) = 2 ∧
    (∀ S : Set ℝ, S ⊆ unit → NullMeasurableSet S volume → volume S = 1/2 →
      (∫⁻ x in unit, if x ∈ S then 3 else 1) = 2) ∧
    (∫⁻ x in unit, if x ∈ range Rat.cast then 7 else 3) = 3 ∧
    (∀ S : ℕ → Set ℝ, (∀ n, S n ⊆ unit) → (∀ n, NullMeasurableSet (S n) volume) →
      Pairwise (Function.onFun Disjoint S) → (∀ n, volume (S n) = 1/4^(n+1)) →
      (∫⁻ x in unit, levels S x) = 4) := by
  refine ⟨steps_integral, ?_, ?_, levels_integral⟩
  · intro S hs hm hv
    rw [two_values S hs hm, hv]
    apply eqn (by norm_num) (by norm_num)
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num [ENNReal.toReal_sub_of_le (by norm_num : (2⁻¹ : ℝ≥0∞) ≤ 1) (by simp)]
  · have hc : (range (Rat.cast : ℚ → ℝ)).Countable := countable_range _
    let S := unit ∩ range (Rat.cast : ℚ → ℝ)
    have he : EqOn (fun x : ℝ => if x ∈ range Rat.cast then (7 : ℝ≥0∞) else 3)
        (fun x => @ite ℝ≥0∞ (x ∈ S) (Classical.propDecidable _) 7 3) unit := by
      intro x hx
      simp [S,hx]
    refine (setLIntegral_congr_fun (show MeasurableSet unit from measurableSet_Icc) he).trans ?_
    refine (two_values S inter_subset_left (measurableSet_Icc.inter hc.measurableSet).nullMeasurableSet 7 3).trans ?_
    rw [(show S.Countable from hc.mono inter_subset_right).measure_zero volume]
    simp

end Arche.Lessons.Astra.ClaimsDevAnaMeasureMonotoneSortedCoins2.Values
