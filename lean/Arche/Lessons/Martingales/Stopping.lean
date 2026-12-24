import Mathlib.Probability.Process.Stopping
import Arche.Lessons.Martingales.Closed

open MeasureTheory Filter Finset
open scoped ENNReal NNReal Topology
noncomputable section
namespace Arche.Lessons.Martingales.Stopping
open Conditional Closed
open LimitTheorems.Martingale (UI tailMean)

variable {Ω : Type*} [M : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Filtration ℕ M} {N : ℕ → Ω → ℝ} {τ : Ω → WithTop ℕ}

omit M in
lemma process_top {ω : Ω} (h : τ ω = ⊤) (n : ℕ) : stoppedProcess N τ n ω = N n ω := by
  simp only [stoppedProcess, h, min_top_right]; rfl

omit M in
lemma process_coe {ω : Ω} {t : ℕ} (h : τ ω = WithTop.some t) (n : ℕ) :
    stoppedProcess N τ n ω = N (min n t) ω := by
  simp only [stoppedProcess, h]
  rcases le_total n t with l | l
  · rw [min_eq_left (WithTop.coe_le_coe.mpr l), min_eq_left l]; rfl
  · rw [min_eq_right (WithTop.coe_le_coe.mpr l), min_eq_right l]; rfl

omit M in
lemma value_coe {ω : Ω} {t : ℕ} (h : τ ω = WithTop.some t) : stoppedValue N τ ω = N t ω := by
  simp only [stoppedValue, h]; rfl

omit M in
lemma process_zero : stoppedProcess N τ 0 = N 0 := by
  ext ω
  cases h : τ ω with
  | top => exact process_top h 0
  | coe t => rw [process_coe h, Nat.zero_min]

omit M in
/-- In the round `n+1` one bets only if one has not stopped by the time `n`. -/
lemma process_succ (n : ℕ) (ω : Ω) : stoppedProcess N τ (n+1) ω =
    stoppedProcess N τ n ω + {ω | (n : WithTop ℕ) < τ ω}.indicator (fun _ => (1:ℝ)) ω *
      (N (n+1) ω - N n ω) := by
  cases h : τ ω with
  | top => simp [process_top h, h]
  | coe t =>
    rw [process_coe h, process_coe h]
    by_cases hn : n < t
    · have : ω ∈ {ω | (n : WithTop ℕ) < τ ω} := by simpa [h] using hn
      rw [Set.indicator_of_mem this, min_eq_left hn, min_eq_left hn.le]; ring
    · have : ω ∉ {ω | (n : WithTop ℕ) < τ ω} := by simpa [h] using hn
      rw [Set.indicator_of_notMem this, min_eq_right (by omega), min_eq_right (by omega)]; ring

/-- Step 1. The stopped game is a martingale. -/
lemma stopped (h : MeasureTheory.Martingale N F μ) (ht : IsStoppingTime F τ) :
    MeasureTheory.Martingale (stoppedProcess N τ) F μ := by
  let I (n : ℕ) : Ω → ℝ := {ω | (n : WithTop ℕ) < τ ω}.indicator fun _ => 1
  have hI (n) : StronglyMeasurable[F n] (I n) := by
    refine stronglyMeasurable_const.indicator ?_
    have := (ht n).compl
    simpa [Set.compl_ofPred] using this
  have bd (n) : ∀ ω, |I n ω| ≤ 1 := fun ω => by
    by_cases hw : (n : WithTop ℕ) < τ ω <;> simp [I, hw]
  have hd (n) : Integrable (fun ω => N (n+1) ω - N n ω) μ := (h.integrable _).sub (h.integrable _)
  have hp (n) : Integrable (fun ω => I n ω * (N (n+1) ω - N n ω)) μ :=
    (hd n).bdd_mul ((hI n).mono (F.le n)).aestronglyMeasurable (ae_of_all _ (bd n))
  have e (n) : stoppedProcess N τ (n+1) =
      stoppedProcess N τ n + fun ω => I n ω * (N (n+1) ω - N n ω) :=
    funext (process_succ n)
  have ad (n) : StronglyMeasurable[F n] (stoppedProcess N τ n) := by
    induction n with
    | zero => rw [process_zero]; exact h.stronglyMeasurable 0
    | succ n ih =>
      rw [e n]
      exact (ih.mono (F.mono n.le_succ)).add (((hI n).mono (F.mono n.le_succ)).mul
        ((h.stronglyMeasurable (n+1)).sub ((h.stronglyMeasurable n).mono (F.mono n.le_succ))))
  have int (n) : Integrable (stoppedProcess N τ n) μ := by
    induction n with
    | zero => rw [process_zero]; exact h.integrable 0
    | succ n ih => rw [e n]; exact ih.add (hp n)
  refine martingale_nat ad int fun n => ?_
  have pull := (conditional (F.le n) (hd n)).2.2.1.2.1 (I n) (hI n) ⟨1, bd n⟩
  have zero := condExp_sub (h.integrable (n+1)) (h.integrable n) (F n)
  have own := condExp_of_stronglyMeasurable (F.le n) (h.stronglyMeasurable n) (h.integrable n)
  have own' := condExp_of_stronglyMeasurable (F.le n) (ad n) (int n)
  rw [own] at zero
  have sum := condExp_add (int n) (hp n) (F n)
  rw [own'] at sum
  rw [e n]
  filter_upwards [pull, zero, sum, h.condExp_ae_eq n.le_succ] with ω h₁ h₂ h₃ h₄
  have h₂ : (μ[fun ω => N (n+1) ω - N n ω | F n]) ω = 0 := by
    refine h₂.trans ?_
    rw [Pi.sub_apply, h₄, sub_self]
  rw [h₃, Pi.add_apply, h₁, h₂, mul_zero, add_zero]

/-- Step 2. The stopped game converges to its final value, almost surely and in the mean. -/
lemma formula (h : MeasureTheory.Martingale N F μ) (ht : IsStoppingTime F τ)
    (hf : ∀ᵐ ω ∂μ, τ ω < ⊤) (hu : UI μ (stoppedProcess N τ)) :
    Integrable (stoppedValue N τ) μ ∧ ∫ ω, stoppedValue N τ ω ∂μ = ∫ ω, N 0 ω ∂μ := by
  have hs := stopped h ht
  obtain ⟨Y, hY, hc⟩ := ((closed hs).1.out 1 3).mp hu
  obtain ⟨ha, hl⟩ := (closed hs).2 Y hY hc
  have e : μ[Y | ⨆ n, F n] =ᵐ[μ] stoppedValue N τ := by
    filter_upwards [ha, hf] with ω h₁ h₂
    refine tendsto_nhds_unique h₁ (tendsto_const_nhds.congr' ?_)
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp h₂.ne
    filter_upwards [eventually_ge_atTop t] with n hn
    rw [process_coe ht.symm, value_coe ht.symm, min_eq_right hn]
  refine ⟨integrable_condExp.congr e, ?_⟩
  rw [← integral_congr_ae e]
  have lim := means hs.integrable integrable_condExp hl Set.univ
  simp only [setIntegral_univ] at lim
  refine tendsto_nhds_unique lim (tendsto_const_nhds.congr fun n => ?_)
  have := hs.setIntegral_eq (Nat.zero_le n) MeasurableSet.univ
  simpa [process_zero] using this

omit [IsProbabilityMeasure μ] in
/-- Variables below one integrable variable are uniformly integrable. -/
lemma dominated {S : ℕ → Ω → ℝ} {Z : Ω → ℝ} (hS : ∀ n, Measurable (S n))
    (hi : ∀ n, Integrable (S n) μ) (hm : Measurable Z) (hZ : Integrable Z μ)
    (h : ∀ n, ∀ᵐ ω ∂μ, |S n ω| ≤ Z ω) : UI μ S := by
  have set {V : Ω → ℝ} (hV : Measurable V) (r : ℝ) : MeasurableSet {ω | r < |V ω|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp hV)
  intro ε hε
  filter_upwards [(tail hm hZ).eventually (gt_mem_nhds hε)] with r hr n
  refine le_trans ?_ hr.le
  unfold tailMean
  rw [← integral_indicator (set (hS n) r), ← integral_indicator (set hm r)]
  refine integral_mono_ae ((hi n).abs.indicator (set (hS n) r)) (hZ.abs.indicator (set hm r)) ?_
  filter_upwards [h n] with ω hw
  have hz := hw.trans (le_abs_self _)
  by_cases h₁ : r < |S n ω|
  · have h₂ : r < |Z ω| := h₁.trans_le hz
    simpa [h₁, h₂] using hz
  · simpa [h₁] using Set.indicator_nonneg (fun _ _ => abs_nonneg _) ω

omit [IsProbabilityMeasure μ] in
/-- The time, with the value zero in place of `∞`, is measurable and has a finite mean. -/
lemma time (ht : IsStoppingTime F τ) (hf : ∀ᵐ ω ∂μ, τ ω < ⊤)
    (he : ∫⁻ ω, ENat.toENNReal (τ ω) ∂μ ≠ ∞) :
    Measurable (fun ω => (((τ ω).untopD 0 : ℕ) : ℝ)) ∧
      Integrable (fun ω => (((τ ω).untopD 0 : ℕ) : ℝ)) μ := by
  have hm : Measurable fun ω => (τ ω).untopD 0 := by
    refine measurable_to_countable' fun k => ?_
    have hk (k : ℕ) : MeasurableSet {ω | τ ω = WithTop.some k} := F.le k _ (ht.measurableSet_eq_of_countable k)
    have top : MeasurableSet {ω | τ ω = ⊤} := by
      have : {ω | τ ω = ⊤} = (⋃ k : ℕ, {ω | τ ω = WithTop.some k})ᶜ := by
        ext ω
        cases h : τ ω <;> simp [h]
      rw [this]
      exact (MeasurableSet.iUnion hk).compl
    have : (fun ω => (τ ω).untopD 0) ⁻¹' {k} = {ω | τ ω = WithTop.some k} ∪ ({ω | τ ω = ⊤} ∩ {_ω | k = 0}) := by
      ext ω
      cases h : τ ω with
      | top => simp [h, eq_comm]
      | coe t => simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_inter_iff,
          Set.mem_ofPred, h, WithTop.untopD_coe, WithTop.coe_inj, WithTop.coe_ne_top, false_and,
          or_false]
    rw [this]
    exact (hk k).union (top.inter (MeasurableSet.const _))
  have hr : Measurable (fun ω => (((τ ω).untopD 0 : ℕ) : ℝ)) := measurable_from_top.comp hm
  refine ⟨hr, (lintegral_ofReal_ne_top_iff_integrable hr.aestronglyMeasurable
    (ae_of_all _ fun _ => Nat.cast_nonneg _)).mp ?_⟩
  convert he using 1
  refine lintegral_congr_ae ?_
  filter_upwards [hf] with ω hw
  obtain ⟨t, e⟩ := WithTop.ne_top_iff_exists.mp hw.ne
  rw [← e]
  simp only [WithTop.untopD_coe, ENNReal.ofReal_natCast]
  exact (ENat.toENNReal_coe t).symm

/-- Step 3 (b). Bounded steps and a finite mean duration give an integrable bound. -/
lemma bounded_steps (h : MeasureTheory.Martingale N F μ) (ht : IsStoppingTime F τ)
    (hf : ∀ᵐ ω ∂μ, τ ω < ⊤) (he : ∫⁻ ω, ENat.toENNReal (τ ω) ∂μ ≠ ∞) {c : ℝ}
    (hc : ∀ n, ∀ᵐ ω ∂μ, |N (n+1) ω - N n ω| ≤ c) : UI μ (stoppedProcess N τ) := by
  have hs := stopped h ht
  obtain ⟨tm, ti⟩ := time ht hf he
  have hN (n) : Measurable (N n) := ((h.stronglyMeasurable n).mono (F.le n)).measurable
  refine dominated (Z := fun ω => |N 0 ω| + c * ((τ ω).untopD 0 : ℕ))
    (fun n => ((hs.stronglyMeasurable n).mono (F.le n)).measurable) hs.integrable
    ((continuous_abs.measurable.comp (hN 0)).add (tm.const_mul c))
    ((h.integrable 0).abs.add (ti.const_mul c)) fun n => ?_
  filter_upwards [hf, ae_all_iff.mpr hc] with ω h₁ h₂
  have c0 : 0 ≤ c := (abs_nonneg _).trans (h₂ 0)
  have walk (k : ℕ) : |N k ω| ≤ |N 0 ω| + c * k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have := abs_sub_abs_le_abs_sub (N (k+1) ω) (N k ω)
      push_cast
      linarith [h₂ k]
  obtain ⟨t, e⟩ := WithTop.ne_top_iff_exists.mp h₁.ne
  rw [process_coe e.symm, ← e]
  refine (walk _).trans ?_
  have : ((min n t : ℕ) : ℝ) ≤ t := by exact_mod_cast min_le_right n t
  rw [WithTop.untopD_coe]
  gcongr

/-- prob.martingales.stopping.proof. The stopped game is a martingale, its limit is the final
value, and each of the two conditions gives an integrable bound. -/
theorem stopping (h : MeasureTheory.Martingale N F μ) (ht : IsStoppingTime F τ)
    (hf : ∀ᵐ ω ∂μ, τ ω < ⊤) :
    (UI μ (stoppedProcess N τ) →
      Integrable (stoppedValue N τ) μ ∧ ∫ ω, stoppedValue N τ ω ∂μ = ∫ ω, N 0 ω ∂μ) ∧
    ((∃ c, ∀ n, ∀ᵐ ω ∂μ, |stoppedProcess N τ n ω| ≤ c) → UI μ (stoppedProcess N τ)) ∧
    (∫⁻ ω, ENat.toENNReal (τ ω) ∂μ ≠ ∞ → (∃ c, ∀ n, ∀ᵐ ω ∂μ, |N (n+1) ω - N n ω| ≤ c) →
      UI μ (stoppedProcess N τ)) := by
  refine ⟨formula h ht hf, fun ⟨c, hc⟩ => ?_, fun he ⟨c, hc⟩ => bounded_steps h ht hf he hc⟩
  have hs := stopped h ht
  exact dominated (fun n => ((hs.stronglyMeasurable n).mono (F.le n)).measurable) hs.integrable
    measurable_const (integrable_const c) hc

end Arche.Lessons.Martingales.Stopping
