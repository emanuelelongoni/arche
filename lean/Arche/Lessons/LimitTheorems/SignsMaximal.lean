import Mathlib
import Arche.Lessons.LimitTheorems.SignsMartingale

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology
noncomputable section
namespace Arche.Lessons.LimitTheorems.SignsMaximal
open Arche.Lessons.LimitTheorems.SignsMartingale

variable {Ω : Type*} [M : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : ℕ → Set Ω}
  (hm : ∀ i, MeasurableSet (E i)) (hi : iIndepSet E μ)
  (hp : ∀ i, μ.real (E i) = 1/2) (a : ℕ → ℝ)

def T (E : ℕ → Set Ω) (a : ℕ → ℝ) (m k : ℕ) (ω : Ω) :=
  ∑ i ∈ Ico m k, bet E a i ω

include hm in
lemma tmeas (m k : ℕ) : Measurable[past hm k] (T E a m k) := by
  unfold T
  apply Finset.measurable_fun_sum
  intro i h
  apply measurableBet
  exact MeasurableSpace.measurableSet_generateFrom ⟨i,(mem_Ico.mp h).2,rfl⟩

include hm in
lemma tlp (m k : ℕ) : MemLp (T E a m k) 2 μ :=
  memLp_finsetSum _ fun i _ => lp hm a i

include hm hi hp in
lemma stopped (m k n : ℕ) (hmk : m ≤ k) (hkn : k ≤ n) {A : Set Ω}
    (hA : MeasurableSet[past hm k] A) {t : ℝ} (ht : 0 < t)
    (hit : ∀ ω ∈ A, t ≤ |T E a m k ω|) :
    μ.real A * t^2 ≤ ∫ ω in A, T E a m n ω ^ 2 ∂μ := by
  have ha := (past hm).le k A hA
  have hzero (i : ℕ) (h : i ∈ Ico k n) :
      ∫ ω in A, bet E a i ω * T E a m k ω ∂μ = 0 := by
    have hki := (mem_Ico.mp h).1
    have hf := ((tmeas hm a m k).indicator hA).mono ((past hm).mono hki) le_rfl
    have he := (fresh hm hi a i hf).integral_mul_eq_mul_integral
      (lp hm a i).aestronglyMeasurable
      ((tlp hm a m k).indicator ha.nullMeasurableSet).aestronglyMeasurable
    rw [fair hm hp a, zero_mul] at he
    rw [← integral_indicator ha]
    convert he using 2
    funext ω
    by_cases hw : ω ∈ A <;> simp [hw]
  have cross : ∫ ω in A, T E a k n ω * T E a m k ω ∂μ = 0 := by
    simp only [T, sum_mul]
    erw [integral_finsetSum (Ico k n) (fun i _ =>
      ((lp hm a i).integrable_mul (tlp hm a m k)).integrableOn)]
    exact sum_eq_zero hzero
  have hle : (∫ _ in A, t^2 ∂μ) ≤ ∫ ω in A,
      T E a m n ω ^ 2 - 2 * (T E a k n ω * T E a m k ω) ∂μ := by
    apply setIntegral_mono_on (integrable_const _).integrableOn
      ((tlp hm a m n).integrable_sq.sub
        (((tlp hm a k n).integrable_mul (tlp hm a m k)).const_mul 2)).integrableOn ha
    intro ω hw
    have hh : T E a m k ω + T E a k n ω = T E a m n ω :=
      sum_Ico_consecutive _ hmk hkn
    simp only [Pi.sub_apply, Pi.mul_apply]
    rw [← hh]
    nlinarith [sq_nonneg (T E a k n ω), pow_le_pow_left₀ ht.le (hit ω hw) 2,
      sq_abs (T E a m k ω)]
  erw [setIntegral_const, smul_eq_mul, integral_sub (tlp hm a m n).integrable_sq.integrableOn
    (((tlp hm a k n).integrable_mul (tlp hm a m k)).const_mul 2).integrableOn,
    integral_const_mul, cross, mul_zero, sub_zero] at hle
  exact hle

def seen (E : ℕ → Set Ω) (a : ℕ → ℝ) (t : ℝ) (m k : ℕ) :=
  {ω | ∃ j, m < j ∧ j ≤ k ∧ t ≤ |T E a m j ω|}

include hm hi hp in
lemma maximal (m n : ℕ) {t : ℝ} (ht : 0 < t) :
    μ.real (seen E a t m n) * t^2 ≤ ∑ i ∈ Ico m n, a i^2 := by
  have aux (k : ℕ) (hk : k ≤ n) :
      MeasurableSet[past hm k] (seen E a t m k) ∧
      μ.real (seen E a t m k) * t^2 ≤ ∫ ω in seen E a t m k, T E a m n ω ^ 2 ∂μ := by
    induction k with
    | zero => simp [seen]
    | succ k ih =>
      obtain ⟨hb,hle⟩ := ih (by omega)
      have hb' := (past hm).mono (Nat.le_succ k) _ hb
      by_cases h : m < k+1
      · let B := seen E a t m k
        let A := {ω | t ≤ |T E a m (k+1) ω|} \ B
        have ha : MeasurableSet[past hm (k+1)] A := by
          have htm := tmeas hm a m (k+1)
          let _ := past hm (k+1)
          apply MeasurableSet.diff _ hb'
          apply measurableSet_le
          · exact measurable_const
          · exact htm.abs
        have dis : Disjoint B A := Set.disjoint_sdiff_right
        have eq : seen E a t m (k+1) = B ∪ A := by
          ext ω
          simp only [A, B, seen, Set.mem_ofPred, Set.mem_union, Set.mem_sdiff]
          grind
        rw [eq]
        refine ⟨hb'.union ha, ?_⟩
        have ha' := (past hm).le _ _ ha
        have hint := (tlp hm a m n (μ := μ)).integrable_sq
        rw [measureReal_union dis ha', add_mul, setIntegral_union dis ha'
          hint.integrableOn hint.integrableOn]
        exact add_le_add hle (stopped hm hi hp a m (k+1) n h.le hk ha ht fun _ hw => hw.1)
      · have he : seen E a t m (k+1) = seen E a t m k := by
          ext ω
          simp only [seen, Set.mem_ofPred]
          grind
        rw [he]
        exact ⟨hb', hle⟩
  rw [← second hm hi hp a (Ico m n)]
  exact (aux n le_rfl).2.trans (setIntegral_le_integral (tlp hm a m n).integrable_sq
    (ae_of_all _ fun _ => sq_nonneg _))


include hm hi hp in
lemma stable (ha : Summable fun i => a i ^ 2) {t : ℝ} (ht : 0 < t) :
    ∀ᵐ ω ∂μ, ∃ m, ∀ k, m < k → |T E a m k ω| < t := by
  let B := {ω | ¬ ∃ m, ∀ k, m < k → |T E a m k ω| < t}
  have bd (m : ℕ) : μ.real B * t^2 ≤ (∑' i, a i^2) - ∑ i ∈ range m, a i^2 := by
    have sub : B ⊆ ⋃ n, seen E a t m n := by
      intro ω hw
      by_contra h
      apply hw
      refine ⟨m, fun k hk => lt_of_not_ge fun he => h ?_⟩
      exact Set.mem_iUnion.mpr ⟨k,k,hk,le_rfl,he⟩
    apply le_trans (mul_le_mul_of_nonneg_right (measureReal_mono (μ := μ) sub) (sq_nonneg t))
    have mono : Monotone (seen E a t m) := by
      rintro n l h ω ⟨j,hj,hk,hh⟩
      exact ⟨j,hj,hk.trans h,hh⟩
    have lim := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
      (tendsto_measure_iUnion_atTop (μ := μ) mono)
    apply le_of_tendsto (lim.mul_const (t^2))
    filter_upwards [eventually_ge_atTop m] with n hn
    apply (maximal hm hi hp a m n ht).trans
    rw [sum_Ico_eq_sub _ hn]
    exact sub_le_sub (ha.sum_le_tsum _ (fun i _ => sq_nonneg _)) le_rfl
  have lim := tendsto_const_nhds (x := ∑' i, a i^2) |>.sub ha.hasSum.tendsto_sum_nat
  have hz := ge_of_tendsto lim (Eventually.of_forall bd)
  rw [sub_self] at hz
  have z : μ.real B = 0 := le_antisymm
    (nonpos_of_mul_nonpos_left hz (sq_pos_of_pos ht)) measureReal_nonneg
  change μ B = 0
  simpa [Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ B)] using congrArg ENNReal.ofReal z

include hm hi hp in
/-- prob.limits.random-signs.proof-by-a-maximal-inequality. First hits and countable thresholds. -/
theorem convergence (ha : Summable fun i => a i ^ 2) :
    ∀ᵐ ω ∂μ, ∃ l : ℝ, Tendsto (fun n => ∑ i ∈ range n, bet E a i ω) atTop (𝓝 l) := by
  filter_upwards [ae_all_iff.mpr (fun j : ℕ => stable hm hi hp a ha
    (by positivity : 0 < 1 / ((j : ℝ)+1)))] with ω hw
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff'.mpr
  intro ε hε
  obtain ⟨j,hj⟩ := exists_nat_one_div_lt hε
  obtain ⟨m,hm'⟩ := hw j
  refine ⟨m, fun k hk => ?_⟩
  rcases hk.eq_or_lt with rfl | h
  · simpa using hε
  rw [Real.dist_eq, ← sum_Ico_eq_sub _ h.le]
  exact (hm' k h).trans hj

end Arche.Lessons.LimitTheorems.SignsMaximal