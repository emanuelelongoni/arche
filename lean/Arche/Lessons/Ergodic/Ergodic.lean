import Mathlib
import Arche.Lessons.Ergodic.Birkhoff

open MeasureTheory Filter Set Function
open scoped ENNReal Topology
noncomputable section
namespace Arche.Lessons.Ergodic.Ergodic
open Arche.Lessons.Ergodic.Birkhoff

set_option linter.dupNamespace false

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X}

def Sets (T : X → X) (μ : Measure X) : Prop :=
  ∀ A : Set X, MeasurableSet A → T ⁻¹' A = A → μ A = 0 ∨ μ A = 1

def Functions (T : X → X) (μ : Measure X) : Prop :=
  ∀ f : X → ℝ, MemLp f 2 μ → f ∘ T =ᵐ[μ] f → ∃ c, f =ᵐ[μ] const X c

def Means (T : X → X) (μ : Measure X) : Prop :=
  ∀ A B : Set X, MeasurableSet A → MeasurableSet B →
    Tendsto (fun n => (∑ i ∈ Finset.range n, μ.real (T^[i] ⁻¹' A ∩ B)) / n)
      atTop (𝓝 (μ.real A * μ.real B))

lemma setsToFunctions (ht : MeasurePreserving T μ μ) (h : Sets T μ) : Functions T μ := by
  intro f hf hi
  let u := hf.aestronglyMeasurable.mk f
  have mu : Measurable u := hf.aestronglyMeasurable.measurable_mk
  have eu : f =ᵐ[μ] u := hf.aestronglyMeasurable.ae_eq_mk
  have inv := (ht.quasiMeasurePreserving.ae_eq_comp eu).symm.trans (hi.trans eu)
  have it (n : ℕ) : u ∘ T^[n] =ᵐ[μ] u := by
    induction n with
    | zero => exact EventuallyEq.rfl
    | succ n ih =>
      rw [iterate_succ, ← comp_assoc]
      exact (ht.quasiMeasurePreserving.ae_eq_comp ih).trans inv
  let g (x : X) := limsup (fun n => u (T^[n] x)) atTop
  have eg : g =ᵐ[μ] u := by
    filter_upwards [ae_all_iff.mpr it] with x hx
    have e : (fun n => u (T^[n] x)) = fun _ : ℕ => u x := funext hx
    unfold g
    rw [e, limsup_const]
  have mg : Measurable g := Measurable.limsup
    (f := fun n x => u (T^[n] x)) (fun n => mu.comp (ht.iterate n).measurable)
  have ig : g ∘ T = g := by
    funext x
    exact limsup_nat_add (fun n => u (T^[n] x)) 1
  suffices ∃ c, g =ᵐ[μ] const X c by
    obtain ⟨c, hc⟩ := this
    exact ⟨c, eu.trans (eg.symm.trans hc)⟩
  apply exists_eventuallyEq_const_of_forall_separating MeasurableSet
  intro U hu
  rcases h _ (mg hu) (by rw [← preimage_comp, ig]) with z | o
  · right
    exact ae_iff.mpr (by simpa [preimage] using z)
  · exact Or.inl ((mem_ae_iff_prob_eq_one (mg hu)).mpr o)

omit [MeasurableSpace X] in
lemma bounds {f : X → ℝ} (fb : ∀ x, f x ∈ Icc (0:ℝ) 1) (T : X → X) (x : X) (n : ℕ) :
    mean T f x n ∈ Icc (0:ℝ) 1 := by
    unfold mean birkhoffSum
    refine ⟨div_nonneg (Finset.sum_nonneg fun i _ => (fb _).1) (by positivity), ?_⟩
    by_cases hn : n = 0
    · simp [hn]
    rw [div_le_iff₀ (by positivity : (0:ℝ) < n), one_mul]
    simpa using (Finset.sum_le_sum (s := Finset.range n)
      (fun i _ => (fb (T^[i] x)).2))

lemma indicatorLimit (ht : MeasurePreserving T μ μ) {A : Set X} (ha : MeasurableSet A) :
    ∃ g : X → ℝ, MemLp g 2 μ ∧ g ∘ T =ᵐ[μ] g ∧
      ∀ᵐ x ∂μ, Tendsto (mean T (A.indicator 1) x) atTop (𝓝 (g x)) := by
  let f : X → ℝ := A.indicator 1
  have mf : Measurable f := measurable_const.indicator ha
  have fi : Integrable f μ := (integrable_const (1:ℝ)).indicator ha
  have fb (x) : f x ∈ Icc (0:ℝ) 1 := by by_cases h : x ∈ A <;> simp [f,h]
  have bounds := bounds fb T
  let g (x : X) := limsup (mean T f x) atTop
  have mg : Measurable g := Measurable.limsup (f := fun n x => mean T f x n)
    (fun n => by unfold mean birkhoffSum; have := ht.measurable; fun_prop)
  have conv : ∀ᵐ x ∂μ, Tendsto (mean T f x) atTop (𝓝 (g x)) := by
    filter_upwards [extended ht fi mf] with x hx
    obtain ⟨l, hl⟩ := hx
    have b : l ∈ Icc ((0:ℝ) : EReal) ((1:ℝ) : EReal) :=
      isClosed_Icc.mem_of_tendsto hl (Eventually.of_forall fun n =>
        ⟨EReal.coe_le_coe_iff.mpr (bounds x n).1, EReal.coe_le_coe_iff.mpr (bounds x n).2⟩)
    have t : Tendsto (mean T f x) atTop (𝓝 l.toReal) := by
      simpa only [comp_def, EReal.toReal_coe] using
        (EReal.tendsto_toReal (lt_of_le_of_lt b.2 (EReal.coe_lt_top _)).ne
          (lt_of_lt_of_le (EReal.bot_lt_coe _) b.1).ne').comp hl
    unfold g
    rwa [t.limsup_eq]
  refine ⟨g, memLp_of_bounded (conv.mono fun x hx =>
    isClosed_Icc.mem_of_tendsto hx (Eventually.of_forall (bounds x))) mg.aestronglyMeasurable 2,
    ?_, conv⟩
  filter_upwards [conv, ht.quasiMeasurePreserving.ae conv] with x hx hy
  have z : Tendsto (fun n => mean T f (T x) n - mean T f x n) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      (tendsto_const_div_atTop_nhds_zero_nat (-1:ℝ))
      (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ))
    all_goals
      intro n
      simp only [mean, ← sub_div, birkhoffSum_apply_sub_birkhoffSum]
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith [(fb x).1, (fb x).2, (fb (T^[n] x)).1, (fb (T^[n] x)).2]
  exact sub_eq_zero.mp (tendsto_nhds_unique (hy.sub hx) z)

lemma functionsToMeans (ht : MeasurePreserving T μ μ) (h : Functions T μ) : Means T μ := by
  intro A B ha hb
  obtain ⟨g, hg, hi, conv⟩ := indicatorLimit ht ha
  obtain ⟨c, hc⟩ := h g hg hi
  let f : X → ℝ := A.indicator 1
  have fb (x) : f x ∈ Icc (0:ℝ) 1 := by by_cases h : x ∈ A <;> simp [f,h]
  have mc : ∀ᵐ x ∂μ, Tendsto (mean T f x) atTop (𝓝 c) := by
    filter_upwards [conv,hc] with x hx he
    exact (show g x = c from he) ▸ hx
  have onSet (S : Set X) (ms : MeasurableSet S) :
      Tendsto (fun n => (∑ i ∈ Finset.range n, μ.real (T^[i] ⁻¹' A ∩ S)) / n)
        atTop (𝓝 (μ.real S * c)) := by
    have mf : Measurable f := measurable_const.indicator ha
    have mm (n : ℕ) : Measurable (fun x => mean T f x n) := by
      unfold mean birkhoffSum
      have := ht.measurable
      fun_prop
    have t := tendsto_integral_of_dominated_convergence (μ := μ.restrict S)
      (F := fun n x => mean T f x n) (f := fun _ => c) (fun _ => (1:ℝ))
      (fun n => (mm n).aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (bounds fb T x n).1]
        exact (bounds fb T x n).2) (ae_restrict_of_ae mc)
    rw [setIntegral_const, smul_eq_mul] at t
    apply t.congr
    intro n
    unfold mean birkhoffSum
    rw [integral_div, integral_finsetSum]
    · congr 1
      apply Finset.sum_congr rfl
      intro i _
      have e : (fun x => f (T^[i] x)) = (T^[i] ⁻¹' A).indicator (1 : X → ℝ) := by
        funext x
        by_cases hx : T^[i] x ∈ A <;> simp [f,hx]
      rw [e, integral_indicator_one (ha.preimage (ht.iterate i).measurable)]
      exact congrArg ENNReal.toReal (Measure.restrict_apply' ms)
    · intro i _
      exact ((ht.iterate i).integrable_comp_of_integrable
        ((integrable_const (1:ℝ)).indicator ha)).integrableOn
  have all := onSet univ MeasurableSet.univ
  have eq (i : ℕ) : μ.real (T^[i] ⁻¹' A) = μ.real A :=
    congrArg ENNReal.toReal ((ht.iterate i).measure_preimage ha.nullMeasurableSet)
  simp only [inter_univ, eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    probReal_univ, one_mul] at all
  have ec : c = μ.real A := tendsto_nhds_unique all (tendsto_const_nhds.congr' (by
    filter_upwards [eventually_gt_atTop 0] with n hn
    field_simp))
  rw [mul_comm, ← ec]
  exact onSet B hb

lemma meansToSets (h : Means T μ) : Sets T μ := by
  intro A ha hi
  have t := h A A ha ha
  have e (i : ℕ) : T^[i] ⁻¹' A = A := by rw [preimage_iterate_eq, iterate_fixed hi]
  simp only [e, inter_self, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at t
  have eq : μ.real A * μ.real A = μ.real A := tendsto_nhds_unique t (tendsto_const_nhds.congr' (by
    filter_upwards [eventually_gt_atTop 0] with n hn
    field_simp))
  have d : μ.real A * (μ.real A - 1) = 0 := by linarith
  rcases mul_eq_zero.mp d with h0 | h1
  · left
    exact (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right (measure_ne_top _ _)
  · exact Or.inr ((ENNReal.toReal_eq_one_iff _).mp (sub_eq_zero.mp h1))

/-- ana.ergodic.ergodic.proof. Sets, invariant real L² functions and Cesàro correlations. -/
theorem equivalence (ht : MeasurePreserving T μ μ) :
    (Sets T μ ↔ Functions T μ) ∧ (Functions T μ ↔ Means T μ) :=
  ⟨⟨setsToFunctions ht, fun h => meansToSets (functionsToMeans ht h)⟩,
    ⟨functionsToMeans ht, fun h => setsToFunctions ht (meansToSets h)⟩⟩

end Arche.Lessons.Ergodic.Ergodic
