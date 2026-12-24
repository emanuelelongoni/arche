import Arche.Lessons.Martingales.Closed
import Mathlib.Probability.Process.PartitionFiltration

open MeasureTheory ProbabilityTheory MeasurableSpace Filter Finset
open scoped ENNReal Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace Arche.Lessons.Martingales.RadonNikodym
open LimitTheorems.Martingale (UI tailMean)

variable {Ω : Type*} {G G' : MeasurableSpace Ω} [M : MeasurableSpace Ω] {μ ν : Measure Ω}
  [IsProbabilityMeasure μ]
  [IsFiniteMeasure ν]

/-- Step 1. If `μ A` is small, then `ν A` is small. -/
lemma small_sets (ac : ∀ A, MeasurableSet A → μ A = 0 → ν A = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ A, MeasurableSet A → μ.real A < δ → ν.real A < ε := by
  by_contra no
  push Not at no
  choose A hA small large using fun n : ℕ => no ((1 / 2) ^ n) (by positivity)
  -- the points that lie in infinitely many of the `A n`
  let U (n : ℕ) : Set Ω := ⋃ k ≥ n, A k
  have hU (n) : MeasurableSet (U n) := MeasurableSet.biUnion (Set.to_countable _) fun k _ => hA k
  have anti : Antitone U := fun a b h ω hω => by
    obtain ⟨k, hk, a⟩ := Set.mem_iUnion₂.mp hω
    exact Set.mem_iUnion₂.mpr ⟨k, le_trans h hk, a⟩
  have zero : μ (⋂ n, U n) = 0 := by
    have fin : ∑' n, μ (A n) ≠ ∞ := by
      refine ne_top_of_le_ne_top ?_ (tsum_le_tsum fun n =>
        (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _) (by positivity)).mpr (small n).le)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
        (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
      exact ENNReal.ofReal_ne_top
    refine measure_mono_null (fun ω h => ?_) (measure_eq_zero_iff_ae_notMem.mpr
      (ae_eventually_notMem fin |>.mono fun ω h => (fun c => c h : ω ∉ {ω | ¬ ∀ᶠ n in atTop, ω ∉ A n})))
    intro c
    obtain ⟨N, hN⟩ := eventually_atTop.mp c
    obtain ⟨k, hk, a⟩ := Set.mem_iUnion₂.mp (Set.mem_iInter.mp h N)
    exact hN k hk a
  have lim : Tendsto (fun n => ν.real (U n)) atTop (𝓝 (ν.real (⋂ n, U n))) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
      (tendsto_measure_iInter_atTop (fun n => (hU n).nullMeasurableSet) anti ⟨0, measure_ne_top _ _⟩)
  have big := ge_of_tendsto' lim fun n => (large n).trans
    (measureReal_mono fun ω h => Set.mem_iUnion₂.mpr ⟨n, le_rfl, h⟩)
  rw [measureReal_def, ac _ (MeasurableSet.iInter hU) zero, ENNReal.toReal_zero] at big
  linarith

/-- `h` is a density of `ν` for the sets of the σ-algebra `G`. -/
structure Density (G : MeasurableSpace Ω) [M : MeasurableSpace Ω] (μ ν : Measure Ω)
    (h : Ω → ℝ) : Prop where
  meas : StronglyMeasurable[G] h
  nonneg : ∀ ω, 0 ≤ h ω
  int : Integrable h μ
  eq : ∀ A, MeasurableSet[G] A → ∫ ω in A, h ω ∂μ = ν.real A

section partition
variable (B : ℕ → Set Ω)

/-- The finitely many parts into which the first `n` sets divide the space. -/
def parts (n : ℕ) : Finset (Set Ω) := (finite_memPartition B n).toFinset

/-- The quotient `ν A / μ A` on each part `A` (`0` if `μ A = 0`). -/
def quot (μ ν : Measure Ω) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ P ∈ parts B n, P.indicator (fun _ => ν.real P / μ.real P) ω

variable {B} (hB : ∀ i, MeasurableSet (B i))
include hB

lemma part_meas {n : ℕ} {P : Set Ω} (h : P ∈ parts B n) :
    MeasurableSet[partitionFiltration hB n] P :=
  measurableSet_partitionFiltration_of_mem hB n ((finite_memPartition B n).mem_toFinset.mp h)

lemma quot_meas (n : ℕ) : StronglyMeasurable[partitionFiltration hB n] (quot B μ ν n) := by
  refine Measurable.stronglyMeasurable (Finset.measurable_sum _ fun P hP => ?_)
  exact Measurable.indicator measurable_const (part_meas hB hP)

lemma quot_nonneg (n : ℕ) (ω : Ω) : 0 ≤ quot B μ ν n ω :=
  sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => by positivity) ω

lemma quot_int (n : ℕ) : Integrable (quot B μ ν n) μ :=
  integrable_finsetSum _ fun _ hP => (integrable_const _).indicator
    ((partitionFiltration hB).le n _ (part_meas hB hP))

/-- A union of parts contains each part or does not meet it. -/
lemma all_or_nothing {n : ℕ} {A P : Set Ω} (hA : MeasurableSet[partitionFiltration hB n] A)
    (hP : P ∈ parts B n) : A ∩ P = ∅ ∨ A ∩ P = P := by
  obtain ⟨S, hS, rfl⟩ := (measurableSet_generateFrom_memPartition_iff B n A).mp hA
  have hP := (finite_memPartition B n).mem_toFinset.mp hP
  by_cases h : P ∈ (S : Set (Set Ω))
  · exact Or.inr (Set.inter_eq_right.mpr (Set.subset_sUnion_of_mem h))
  · refine Or.inl (Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_sUnion_left.mpr fun Q hQ => ?_))
    exact disjoint_memPartition B n (hS hQ) hP fun e => h (e ▸ hQ)

lemma quot_eq (ac : ∀ A, MeasurableSet A → μ A = 0 → ν A = 0) (n : ℕ) {A : Set Ω}
    (hA : MeasurableSet[partitionFiltration hB n] A) :
    ∫ ω in A, quot B μ ν n ω ∂μ = ν.real A := by
  have le := (partitionFiltration hB).le n
  have hP {P} (h : P ∈ parts B n) := le _ (part_meas hB h)
  have cover : A = ⋃ P ∈ parts B n, A ∩ P := by
    rw [← Set.inter_iUnion₂]
    have : ⋃ P ∈ parts B n, P = Set.univ := by
      rw [← sUnion_memPartition B n, Set.sUnion_eq_biUnion]
      simp [parts]
    rw [this, Set.inter_univ]
  have disj : (↑(parts B n) : Set (Set Ω)).PairwiseDisjoint fun P => A ∩ P := by
    intro P hP Q hQ h
    refine Disjoint.mono Set.inter_subset_right Set.inter_subset_right ?_
    exact disjoint_memPartition B n ((finite_memPartition B n).mem_toFinset.mp hP)
      ((finite_memPartition B n).mem_toFinset.mp hQ) h
  unfold quot
  rw [integral_finsetSum _ fun P h => ((integrable_const _).indicator (hP h)).integrableOn]
  conv_rhs => rw [cover, measureReal_biUnion_finset disj fun P h => (le _ hA).inter (hP h)]
  refine sum_congr rfl fun P h => ?_
  rw [setIntegral_indicator (hP h), setIntegral_const, smul_eq_mul]
  rcases all_or_nothing hB hA h with e | e <;> rw [e]
  · simp
  · by_cases z : μ P = 0
    · rw [measureReal_def, measureReal_def, z, ac P (hP h) z]; simp
    · have : μ.real P ≠ 0 := fun c => z ((measureReal_eq_zero_iff).mp c)
      field_simp

/-- The quotients form a martingale. -/
lemma quot_martingale (ac : ∀ A, MeasurableSet A → μ A = 0 → ν A = 0) :
    MeasureTheory.Martingale (quot B μ ν) (partitionFiltration hB) μ := by
  refine martingale_nat (quot_meas hB) (quot_int hB) fun n => ?_
  refine ae_eq_condExp_of_forall_setIntegral_eq ((partitionFiltration hB).le n) (quot_int hB _)
    (fun _ _ _ => (quot_int hB n).integrableOn) (fun A hA _ => ?_)
    (quot_meas hB n).aestronglyMeasurable
  rw [quot_eq hB ac n hA, quot_eq hB ac (n + 1) ((partitionFiltration hB).mono n.le_succ _ hA)]

/-- By Step 1 the quotients are uniformly integrable. -/
lemma quot_ui (ac : ∀ A, MeasurableSet A → μ A = 0 → ν A = 0) : UI μ (quot B μ ν) := by
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := small_sets ac hε
  filter_upwards [eventually_gt_atTop (ν.real Set.univ / δ), eventually_gt_atTop 0] with r hr r0 n
  have abs (ω : Ω) : |quot B μ ν n ω| = quot B μ ν n ω := abs_of_nonneg (quot_nonneg hB n ω)
  have hA : MeasurableSet[partitionFiltration hB n] {ω | r < quot B μ ν n ω} :=
    (quot_meas hB n).measurable measurableSet_Ioi
  unfold tailMean
  simp_rw [abs]
  rw [quot_eq hB ac n hA]
  refine (h _ ((partitionFiltration hB).le n _ hA) ?_).le
  have mark : r * μ.real {ω | r < quot B μ ν n ω} ≤ ν.real {ω | r < quot B μ ν n ω} := by
    rw [← quot_eq hB ac n hA, mul_comm, ← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_mono_on (integrable_const r).integrableOn (quot_int hB n).integrableOn
      ((partitionFiltration hB).le n _ hA) fun ω hω => le_of_lt hω
  have all : ν.real {ω | r < quot B μ ν n ω} ≤ ν.real Set.univ := measureReal_mono (Set.subset_univ _)
  rw [div_lt_iff₀ hδ] at hr
  by_contra c
  have := mul_le_mul_of_nonneg_left (not_lt.mp c) r0.le
  linarith

omit hB in
/-- The σ-algebra generated by the sets `B 0, B 1, …`. -/
@[reducible] def gen (B : ℕ → Set Ω) : MeasurableSpace Ω := MeasurableSpace.generateFrom (Set.range B)

/-- Step 2. A density for a σ-algebra with countably many generators. -/
lemma countable_case (ac : ∀ A, MeasurableSet A → μ A = 0 → ν A = 0) :
    ∃ h, Density (gen B) μ ν h := by
  have mart := quot_martingale hB ac
  obtain ⟨Y, hY, hc⟩ := ((Closed.closed mart).1.out 1 3).mp (quot_ui hB ac)
  obtain ⟨_, lim⟩ := (Closed.closed mart).2 Y hY hc
  rw [iSup_partitionFiltration_eq_generateFrom_range hB] at lim
  have le : gen B ≤ M := MeasurableSpace.generateFrom_le (by rintro _ ⟨i, rfl⟩; exact hB i)
  set h := μ[Y | gen B] with hh
  have hi : Integrable h μ := integrable_condExp
  have hm : StronglyMeasurable[gen B] h := stronglyMeasurable_condExp
  -- the equation holds for the sets of the finite divisions
  have finite (n : ℕ) (A : Set Ω) (hA : MeasurableSet[partitionFiltration hB n] A) :
      ∫ ω in A, h ω ∂μ = ν.real A := by
    have l : Tendsto (fun k => ∫ ω in A, quot B μ ν k ω ∂μ) atTop (𝓝 (∫ ω in A, h ω ∂μ)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) lim
      rw [← integral_sub (quot_int hB k).integrableOn hi.integrableOn]
      refine (norm_integral_le_integral_norm _).trans ?_
      exact setIntegral_le_integral ((quot_int hB k).sub hi).norm (ae_of_all _ fun _ => norm_nonneg _)
    refine tendsto_nhds_unique l (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop n] with k hk
    exact (quot_eq hB ac k ((partitionFiltration hB).mono hk _ hA)).symm
  -- Dynkin's lemma
  have all : ∀ A, MeasurableSet[gen B] A → ∫ ω in A, h ω ∂μ = ν.real A := by
    have gener : gen B = MeasurableSpace.generateFrom {A | ∃ n, MeasurableSet[partitionFiltration hB n] A} := by
      refine (iSup_partitionFiltration_eq_generateFrom_range hB).symm.trans ?_
      exact (MeasurableSpace.measurableSpace_iSup_eq _)
    have pi : IsPiSystem {A | ∃ n, MeasurableSet[partitionFiltration hB n] A} := by
      rintro A ⟨n, hA⟩ A' ⟨k, hA'⟩ _
      exact ⟨max n k, MeasurableSet.inter ((partitionFiltration hB).mono (le_max_left _ _) _ hA)
        ((partitionFiltration hB).mono (le_max_right _ _) _ hA')⟩
    intro A hA
    induction A, hA using MeasurableSpace.induction_on_inter gener pi with
    | empty => simp
    | basic A h => obtain ⟨n, hA⟩ := h; exact finite n A hA
    | compl A hA ih =>
      have a := integral_add_compl (le _ hA) hi
      have b := finite 0 Set.univ MeasurableSet.univ
      rw [setIntegral_univ] at b
      rw [measureReal_compl (le _ hA)]
      linarith
    | iUnion A dis hA ih =>
      rw [integral_iUnion (fun i => le _ (hA i)) dis hi.integrableOn, measureReal_def,
        measure_iUnion dis fun i => le _ (hA i), ENNReal.tsum_toReal_eq fun _ => measure_ne_top _ _]
      exact tsum_congr ih
  -- a version that is nowhere negative
  have pos : ∀ᵐ ω ∂μ, 0 ≤ h ω := by
    have hA : MeasurableSet[gen B] {ω | h ω < 0} := hm.measurable measurableSet_Iio
    have z : ∫ ω in {ω | h ω < 0}, -h ω ∂μ ≤ 0 := by
      rw [integral_neg, all _ hA]
      exact neg_nonpos.mpr measureReal_nonneg
    have nn : 0 ≤ᵐ[μ.restrict {ω | h ω < 0}] fun ω => -h ω :=
      (ae_restrict_mem (le _ hA)).mono fun ω (c : h ω < 0) => by
        simp only [Pi.zero_apply]; linarith
    have e := (integral_eq_zero_iff_of_nonneg_ae nn hi.neg.integrableOn).mp
      (le_antisymm z (integral_nonneg_of_ae nn))
    filter_upwards [(ae_restrict_iff' (le _ hA)).mp e] with ω c
    by_contra d
    have := c (not_le.mp d)
    simp only [Pi.zero_apply] at this
    linarith
  have same : (fun ω => max (h ω) 0) =ᵐ[μ] h := pos.mono fun ω c => max_eq_left c
  refine ⟨fun ω => max (h ω) 0, ?_, fun ω => le_max_right _ _, hi.congr same.symm, fun A hA => ?_⟩
  · exact (hm.measurable.max measurable_const).stronglyMeasurable
  · rw [← all A hA]
    exact integral_congr_ae (ae_restrict_of_ae same)

end partition

/-! ### Step 3 -/

/-- The number `∫ exp(-h) dμ`. -/
def J (μ : Measure Ω) (h : Ω → ℝ) : ℝ := ∫ ω, Real.exp (-h ω) ∂μ

namespace Density
variable {h h' : Ω → ℝ}

lemma exp_int (le : G ≤ M) (d : Density G μ ν h) : Integrable (fun ω => Real.exp (-h ω)) μ := by
  refine Integrable.of_bound (Real.measurable_exp.comp (d.meas.mono le).measurable.neg
    ).aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (d.nonneg ω))

lemma J_le (le : G ≤ M) (d : Density G μ ν h) : J μ h ≤ 1 := by
  have := integral_mono (d.exp_int le) (integrable_const (1 : ℝ)) fun ω =>
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (d.nonneg ω))
  simpa [J] using this

/-- The density for the smaller σ-algebra is the conditional expectation of the other one. -/
lemma cond (hG : G ≤ G') (le' : G' ≤ M) (d : Density G μ ν h) (d' : Density G' μ ν h') :
    h =ᵐ[μ] μ[h' | G] :=
  ae_eq_condExp_of_forall_setIntegral_eq (hG.trans le') d'.int (fun _ _ _ => d.int.integrableOn)
    (fun A hA _ => by rw [d.eq A hA, d'.eq A (hG _ hA)]) d.meas.aestronglyMeasurable

/-- Jensen's inequality for `exp(-x)`, with the case of equality: the tangent at `h` lies below the
graph and touches it only at `h`. -/
lemma jensen (hG : G ≤ G') (le' : G' ≤ M) (d : Density G μ ν h) (d' : Density G' μ ν h') :
    J μ h ≤ J μ h' ∧ (J μ h' = J μ h → h' =ᵐ[μ] h) := by
  have le := hG.trans le'
  have em : StronglyMeasurable[G] fun ω => Real.exp (-h ω) :=
    (Real.measurable_exp.comp d.meas.measurable.neg).stronglyMeasurable
  have eb (ω : Ω) : |Real.exp (-h ω)| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (d.nonneg ω))
  have dint : Integrable (fun ω => h' ω - h ω) μ := d'.int.sub d.int
  have pint : Integrable (fun ω => Real.exp (-h ω) * (h' ω - h ω)) μ :=
    dint.bdd_mul (em.mono le).aestronglyMeasurable (ae_of_all _ eb)
  -- the linear term has the mean `0`
  have lin : ∫ ω, Real.exp (-h ω) * (h' ω - h ω) ∂μ = 0 := by
    have pull := (Conditional.conditional le dint).2.2.1.2.1 _ em ⟨1, eb⟩
    have z : μ[fun ω => h' ω - h ω | G] =ᵐ[μ] 0 := by
      have own := condExp_of_stronglyMeasurable le d.meas d.int
      have s := condExp_sub d'.int d.int G
      rw [own] at s
      filter_upwards [s, d.cond hG le' d'] with ω a b
      refine a.trans ?_
      rw [Pi.sub_apply, ← b, sub_self]; rfl
    rw [← integral_condExp le, integral_congr_ae pull]
    have : (fun ω => Real.exp (-h ω) * (μ[fun ω => h' ω - h ω | G]) ω) =ᵐ[μ] fun _ => 0 :=
      z.mono fun ω a => by simp only [a, Pi.zero_apply, mul_zero]
    rw [integral_congr_ae this, integral_zero]
  let D (ω : Ω) : ℝ := Real.exp (-h' ω) - Real.exp (-h ω) + Real.exp (-h ω) * (h' ω - h ω)
  have D0 (ω : Ω) : 0 ≤ D ω ∧ (D ω = 0 → h' ω = h ω) := by
    have e : D ω = Real.exp (-h ω) * (Real.exp (h ω - h' ω) - ((h ω - h' ω) + 1)) := by
      have : Real.exp (-h' ω) = Real.exp (-h ω) * Real.exp (h ω - h' ω) := by
        rw [← Real.exp_add]; congr 1; ring
      simp only [D, this]; ring
    rw [e]
    refine ⟨mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (Real.add_one_le_exp _)), fun z => ?_⟩
    by_contra ne
    have := Real.add_one_lt_exp (sub_ne_zero.mpr fun c => ne c.symm)
    rcases mul_eq_zero.mp z with c | c
    · exact (Real.exp_pos _).ne' c
    · linarith
  have i1 := d'.exp_int le'
  have i2 := d.exp_int le
  have Dint : Integrable D μ := (i1.sub i2).add pint
  have total : ∫ ω, D ω ∂μ = J μ h' - J μ h := by
    have a := integral_add (i1.sub i2) pint
    have b := integral_sub i1 i2
    rw [lin, add_zero] at a
    exact a.trans b
  refine ⟨?_, fun e => ?_⟩
  · have := integral_nonneg (μ := μ) fun ω => (D0 ω).1
    linarith
  · rw [e, sub_self] at total
    exact ((integral_eq_zero_iff_of_nonneg (fun ω => (D0 ω).1) Dint).mp total).mono
      fun ω a => (D0 ω).2 a

end Density

/-- Step 3. A density for all measurable sets. -/
lemma general (ac : ∀ A, MeasurableSet A → μ A = 0 → ν A = 0) : ∃ h, Density M μ ν h := by
  -- the σ-algebras with countably many generators, given by their generators
  let Gens := {B : ℕ → Set Ω // ∀ i, MeasurableSet (B i)}
  let σ (B : Gens) := gen B.1
  have le (B : Gens) : σ B ≤ M :=
    MeasurableSpace.generateFrom_le (by rintro _ ⟨i, rfl⟩; exact B.2 i)
  choose h d using fun B : Gens => countable_case B.2 ac
  have ne : (Set.range fun B => J μ (h B)).Nonempty := ⟨_, ⟨fun _ => ∅, fun _ => .empty⟩, rfl⟩
  have bdd : BddAbove (Set.range fun B => J μ (h B)) :=
    ⟨1, by rintro _ ⟨B, rfl⟩; exact (d B).J_le (le B)⟩
  -- a σ-algebra for which the supremum is attained
  obtain ⟨C, hC⟩ : ∃ C, ∀ B, J μ (h B) ≤ J μ (h C) := by
    have near (n : ℕ) : ∃ B, sSup (Set.range fun B => J μ (h B)) - 1 / ((n : ℝ) + 1) < J μ (h B) := by
      obtain ⟨_, ⟨B, rfl⟩, l⟩ := exists_lt_of_lt_csSup ne
        (sub_lt_self (sSup (Set.range fun B => J μ (h B))) (show 0 < 1 / ((n : ℝ) + 1) by positivity))
      exact ⟨B, l⟩
    choose B hB using near
    let C : Gens := ⟨fun i => (B i.unpair.1).1 i.unpair.2, fun i => (B _).2 _⟩
    have sub (n : ℕ) : σ (B n) ≤ σ C := by
      refine MeasurableSpace.generateFrom_mono ?_
      rintro _ ⟨i, rfl⟩
      exact ⟨Nat.pair n i, by simp [C]⟩
    refine ⟨C, fun B' => (le_csSup bdd ⟨B', rfl⟩).trans ?_⟩
    have lim : Tendsto (fun n : ℕ => sSup (Set.range fun B => J μ (h B)) - 1 / ((n : ℝ) + 1)) atTop
        (𝓝 (sSup (Set.range fun B => J μ (h B)))) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_sub
        (sSup (Set.range fun B => J μ (h B)))
    exact le_of_tendsto' lim fun n =>
      (hB n).le.trans ((d (B n)).jensen (sub n) (le C) (d C)).1
  refine ⟨h C, (d C).meas.mono (le C), (d C).nonneg, (d C).int, fun A hA => ?_⟩
  -- one more generator does not change the density
  let C' : Gens := ⟨fun i => Nat.casesOn i A C.1, fun i => by cases i; exacts [hA, C.2 _]⟩
  have sub : σ C ≤ σ C' := by
    refine MeasurableSpace.generateFrom_mono ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨i + 1, rfl⟩
  have j := (d C).jensen sub (le C') (d C')
  have same := j.2 (le_antisymm (hC C') j.1)
  have mA : MeasurableSet[σ C'] A := MeasurableSpace.measurableSet_generateFrom ⟨0, rfl⟩
  rw [← (d C').eq A mA]
  exact (integral_congr_ae (ae_restrict_of_ae same)).symm

omit [IsProbabilityMeasure μ] in
/-- Step 4. Two densities agree almost everywhere. -/
lemma unique {h h' : Ω → ℝ} (hm : Measurable h) (hm' : Measurable h') (h0 : ∀ ω, 0 ≤ h ω)
    (h0' : ∀ ω, 0 ≤ h' ω)
    (e : ∀ A, MeasurableSet A → ν A = ∫⁻ ω in A, ENNReal.ofReal (h ω) ∂μ)
    (e' : ∀ A, MeasurableSet A → ν A = ∫⁻ ω in A, ENNReal.ofReal (h' ω) ∂μ) : h =ᵐ[μ] h' := by
  have int {g : Ω → ℝ} (gm : Measurable g) (g0 : ∀ ω, 0 ≤ g ω)
      (ge : ∀ A, MeasurableSet A → ν A = ∫⁻ ω in A, ENNReal.ofReal (g ω) ∂μ) :
      Integrable g μ ∧ ∀ A, MeasurableSet A → ∫ ω in A, g ω ∂μ = ν.real A := by
    refine ⟨⟨gm.aestronglyMeasurable, ?_⟩, fun A hA => ?_⟩
    · rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ g0), ← setLIntegral_univ, ← ge _ .univ]
      exact measure_lt_top ν _
    · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ g0) gm.aestronglyMeasurable, ← ge A hA]
      rfl
  have half {g g' : Ω → ℝ} (gm : Measurable g) (gm' : Measurable g') (i : Integrable g μ)
      (i' : Integrable g' μ) (s : ∀ A, MeasurableSet A → ∫ ω in A, g ω ∂μ = ∫ ω in A, g' ω ∂μ) :
      ∀ᵐ ω ∂μ, g ω ≤ g' ω := by
    have hA : MeasurableSet {ω | g' ω < g ω} := measurableSet_lt gm' gm
    have z : ∫ ω in {ω | g' ω < g ω}, (g ω - g' ω) ∂μ = 0 := by
      rw [integral_sub i.integrableOn i'.integrableOn, s _ hA, sub_self]
    have nn : 0 ≤ᵐ[μ.restrict {ω | g' ω < g ω}] fun ω => g ω - g' ω :=
      (ae_restrict_mem hA).mono fun ω (c : g' ω < g ω) => (sub_pos.mpr c).le
    have := (integral_eq_zero_iff_of_nonneg_ae nn (i.sub i').integrableOn).mp z
    filter_upwards [(ae_restrict_iff' hA).mp this] with ω c
    by_contra l
    exact (sub_pos.mpr (not_le.mp l)).ne' (c (not_le.mp l))
  obtain ⟨i, s⟩ := int hm h0 e
  obtain ⟨i', s'⟩ := int hm' h0' e'
  filter_upwards [half hm hm' i i' fun A hA => (s A hA).trans (s' A hA).symm,
    half hm' hm i' i fun A hA => (s' A hA).trans (s A hA).symm] with ω a b
  exact le_antisymm a b

end Arche.Lessons.Martingales.RadonNikodym

namespace Arche.Lessons.Martingales.RadonNikodym

/-- ana.measure.radon-nikodym.proof-by-martingales. If `ν` vanishes wherever `μ` does, then `ν` has a
density with respect to `μ`, and two densities agree `μ`-almost everywhere. -/
theorem densities {Ω : Type*} [MeasurableSpace Ω] (μ ν : Measure Ω) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (ac : ∀ A, MeasurableSet A → μ A = 0 → ν A = 0) :
    (∃ h : Ω → ℝ, Measurable h ∧ (∀ ω, 0 ≤ h ω) ∧
      ∀ A, MeasurableSet A → ν A = ∫⁻ ω in A, ENNReal.ofReal (h ω) ∂μ) ∧
    ∀ h h' : Ω → ℝ, Measurable h → Measurable h' → (∀ ω, 0 ≤ h ω) → (∀ ω, 0 ≤ h' ω) →
      (∀ A, MeasurableSet A → ν A = ∫⁻ ω in A, ENNReal.ofReal (h ω) ∂μ) →
      (∀ A, MeasurableSet A → ν A = ∫⁻ ω in A, ENNReal.ofReal (h' ω) ∂μ) → h =ᵐ[μ] h' := by
  refine ⟨?_, fun h h' hm hm' h0 h0' e e' => unique hm hm' h0 h0' e e'⟩
  by_cases z : μ Set.univ = 0
  · -- the trivial case
    refine ⟨fun _ => 0, measurable_const, fun _ => le_rfl, fun A hA => ?_⟩
    rw [ac A hA (measure_mono_null (Set.subset_univ A) z)]
    simp
  · -- otherwise the total mass may be taken as `1`
    have : NeZero μ := ⟨fun c => z (by simp [c])⟩
    let c : ℝ≥0∞ := (μ Set.univ)⁻¹
    have c0 : c ≠ 0 := ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)
    have ct : c ≠ ∞ := ENNReal.inv_ne_top.mpr z
    have : IsProbabilityMeasure (c • μ) := ⟨by
      rw [smul_apply, smul_eq_mul]; exact ENNReal.inv_mul_cancel z (measure_ne_top _ _)⟩
    obtain ⟨h, d⟩ := general (μ := c • μ) (ν := ν) fun A hA a => ac A hA (by
      rw [smul_apply, smul_eq_mul] at a
      exact (mul_eq_zero.mp a).resolve_left c0)
    have hm := d.meas.measurable
    refine ⟨fun ω => c.toReal * h ω, hm.const_mul _,
      fun ω => mul_nonneg ENNReal.toReal_nonneg (d.nonneg ω), fun A hA => ?_⟩
    have e := d.eq A hA
    simp_rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ct]
    rw [lintegral_const_mul _ hm.ennreal_ofReal, ← smul_eq_mul, ← lintegral_smul_measure,
      ← Measure.restrict_smul, ← ofReal_integral_eq_lintegral_ofReal d.int.integrableOn
        (ae_of_all _ d.nonneg), e, ofReal_measureReal]

end Arche.Lessons.Martingales.RadonNikodym
