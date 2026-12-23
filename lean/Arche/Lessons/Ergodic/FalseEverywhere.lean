import Mathlib
import Arche.Lessons.Ergodic.Birkhoff

open MeasureTheory Filter Set Function
open scoped ENNReal Topology
noncomputable section
namespace Arche.Lessons.Ergodic.FalseEverywhere
open Arche.Lessons.Ergodic.Birkhoff

open ProbabilityTheory MeasureTheory.Measure
open scoped symmDiff

abbrev Ω := ℕ → Bool
def shift (x : Ω) : Ω := fun i => x (i+1)
def bit (x : Ω) : ℝ := if x 0 then 1 else 0

lemma coord (x : Ω) (n i : ℕ) : shift^[n] x i = x (i+n) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply']
    change shift^[n] x (i+1) = _
    rw [ih, show i+1+n = i+n.succ by omega]

variable (ν : Measure Bool) [IsProbabilityMeasure ν]
abbrev law := infinitePi (fun _ : ℕ => ν)

lemma independent : iIndepFun (fun i (x : Ω) => x i) (law ν) := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (by fun_prop), Measure.map_id']
  unfold law
  congr
  funext i
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ => ν) i).map_eq.symm

lemma preserves : MeasurePreserving shift (law ν) (law ν) := by
  refine ⟨by unfold shift; fun_prop, ?_⟩
  have h := (independent ν).precomp (g := Nat.succ) Nat.succ_injective
  refine (h.map_fun_eq_infinitePi_map (by fun_prop)).trans ?_
  congr
  funext i
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ => ν) (i+1)).map_eq

lemma separate (A B : Set Ω) (ha : MeasurableSet A)
    (hb : B ∈ measurableCylinders (fun _ : ℕ => Bool)) :
    ∀ᶠ n in atTop, law ν (shift^[n] ⁻¹' A ∩ B) = law ν A * law ν B := by
  obtain ⟨s, U, hu, rfl⟩ := (mem_measurableCylinders B).mp hb
  filter_upwards [eventually_gt_atTop (s.sup id)] with n hn
  have d : Disjoint (Ici n) (s : Set ℕ) := by
    refine Set.disjoint_left.mpr fun i hi his => ?_
    exact (not_le.mpr hn) (le_trans hi (Finset.le_sup (f := id) his))
  let read : (Ici n → Bool) → Ω := fun y i => y ⟨i+n, by simp⟩
  have e : shift^[n] = read ∘ (fun (x : Ω) (i : Ici n) => x i) :=
    funext fun x => funext (coord x n)
  have p := (independent ν).indepFun_set _ _ d (by fun_prop)
  have q := p.measure_inter_preimage_eq_mul (read ⁻¹' A) U
    (ha.preimage (by unfold read; fun_prop)) hu
  rw [← ((preserves ν).iterate n).measure_preimage ha.nullMeasurableSet, e]
  exact q

/-- ana.ergodic.false-everywhere.witness. Mixing by independence of disjoint coordinates. -/
theorem mixing (A B : Set Ω) (ha : MeasurableSet A) (hb : MeasurableSet B) :
    Tendsto (fun n => (law ν).real (shift^[n] ⁻¹' A ∩ B)) atTop
      (𝓝 ((law ν).real A * (law ν).real B)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let C := measurableCylinders (fun _ : ℕ => Bool)
  have cov : ∃ D : Set (Set Ω), D.Countable ∧ D ⊆ C ∧ law ν (⋃₀ D)ᶜ = 0 :=
    ⟨{univ}, countable_singleton _, singleton_subset_iff.mpr (univ_mem_measurableCylinders _),
      by simp⟩
  obtain ⟨V, hv, hd⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    isSetRing_measurableCylinders cov generateFrom_measurableCylinders.symm hb
      (ENNReal.ofReal_pos.mpr (show 0 < ε/2 by positivity))
  have mv := MeasurableSet.of_mem_measurableCylinders hv
  have small : (law ν).real (V ∆ B) < ε/2 := by
    simpa [Measure.real, ENNReal.toReal_ofReal (by positivity : 0 ≤ ε/2)] using
      ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hd
  filter_upwards [separate ν A V ha hv] with n hn
  let P := shift^[n] ⁻¹' A
  have mp : MeasurableSet P := ha.preimage ((preserves ν).iterate n).measurable
  have eq : (law ν).real (P ∩ V) = (law ν).real A * (law ν).real V := by
    unfold Measure.real P
    rw [hn, ENNReal.toReal_mul]
  have b := abs_measureReal_sub_le_measureReal_symmDiff (μ := law ν)
    mv.nullMeasurableSet hb.nullMeasurableSet
  have c := abs_measureReal_sub_le_measureReal_symmDiff (μ := law ν)
    (mp.inter mv).nullMeasurableSet (mp.inter hb).nullMeasurableSet
  have sub : (P ∩ V) ∆ (P ∩ B) ⊆ V ∆ B := by intro x; simp [mem_symmDiff]; tauto
  have l := abs_lt.mp ((c.trans (measureReal_mono sub)).trans_lt small)
  have r := abs_lt.mp (b.trans_lt small)
  have u : (law ν).real A ≤ 1 := (measureReal_mono (subset_univ A)).trans_eq probReal_univ
  have z : 0 ≤ (law ν).real A := measureReal_nonneg
  rw [Real.dist_eq]
  change |(law ν).real (P ∩ B) - _| < ε
  rw [eq] at l
  apply abs_lt.mpr
  constructor <;> nlinarith

lemma zeroOne (A : Set Ω) (ha : MeasurableSet A) (hi : shift ⁻¹' A = A) :
    law ν A = 0 ∨ law ν A = 1 := by
  have t := mixing ν A A ha ha
  have e (n : ℕ) : shift^[n] ⁻¹' A = A := by rw [preimage_iterate_eq, iterate_fixed hi]
  simp only [e, inter_self] at t
  have h : (law ν).real A = (law ν).real A * (law ν).real A :=
    tendsto_nhds_unique tendsto_const_nhds t
  have d : (law ν).real A * ((law ν).real A - 1) = 0 := by linarith
  rcases mul_eq_zero.mp d with h0 | h1
  · left
    exact (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right (measure_ne_top _ _)
  · exact Or.inr ((ENNReal.toReal_eq_one_iff _).mp (sub_eq_zero.mp h1))

open Classical in
def path : Ω := fun i => decide (∃ j : ℕ, 4^j ≤ i+1 ∧ i+1 < 2*4^j)

def total (n : ℕ) := birkhoffSum shift bit n path
def avg (n : ℕ) := total n / n

lemma segment (n k : ℕ) (b : Bool) (h : ∀ i < k, path (n+i) = b) :
    total (n+k) = total n + k * (if b then (1:ℝ) else 0) := by
  unfold total birkhoffSum
  rw [Finset.sum_range_add]
  congr 1
  calc
    _ = ∑ _i ∈ Finset.range k, (if b then (1:ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [bit, coord, h i (Finset.mem_range.mp hi)]
    _ = _ := by simp

lemma ones (j : ℕ) : total (2*4^j-1) = total (4^j-1) + (4:ℝ)^j := by
  have hp : 0 < (4:ℕ)^j := by positivity
  have e := segment (4^j-1) (4^j) true (by
    intro i hi
    simp only [path, decide_eq_true_eq]
    exact ⟨j, by omega, by omega⟩)
  rw [show 4^j-1+4^j = 2*4^j-1 by omega] at e
  simpa using e

lemma zeros (j : ℕ) : total (4^(j+1)-1) = total (2*4^j-1) := by
  have hp : 0 < (4:ℕ)^j := by positivity
  have e := segment (2*4^j-1) (2*4^j) false (by
    intro i hi
    simp only [path, decide_eq_false_iff_not]
    rintro ⟨k, hk, hk'⟩
    by_cases h : k ≤ j
    · have h' : (4:ℕ)^k ≤ 4^j := by gcongr
      omega
    · have h' : (4:ℕ)^(j+1) ≤ 4^k := by gcongr; omega
      rw [pow_succ] at h'
      omega)
  rw [show 2*4^j-1+2*4^j = 4^(j+1)-1 by rw [pow_succ]; omega] at e
  simpa using e

lemma count (j : ℕ) : 3 * total (4^j-1) = (4:ℝ)^j - 1 := by
  induction j with
  | zero => simp [total]
  | succ j ih => rw [zeros, ones, pow_succ]; linarith

lemma swing (j : ℕ) : 1/2 < avg (2*4^j-1) ∧ avg (4^(j+1)-1) = 1/3 := by
  have hp : 1 ≤ (4:ℕ)^j := by exact Nat.one_le_pow _ _ (by decide)
  have h : (1:ℝ) ≤ 4^j := by exact_mod_cast hp
  have q : 1 < (4:ℕ)^(j+1) := by rw [pow_succ]; omega
  unfold avg
  constructor
  · rw [ones, lt_div_iff₀ (by exact_mod_cast (show 0 < 2*4^j-1 by omega) :
        (0:ℝ) < ↑(2*4^j-1 : ℕ)), Nat.cast_sub (by omega : 1 ≤ 2*4^j)]
    push_cast
    linarith [count j]
  · rw [div_eq_iff (by exact_mod_cast (show 4^(j+1)-1 ≠ (0:ℕ) by omega) :
        (↑(4^(j+1)-1 : ℕ) : ℝ) ≠ 0), Nat.cast_sub q.le]
    push_cast
    linarith [count (j+1)]

/-- ana.ergodic.false-everywhere.witness. The continuous first bit on the
compact binary shift has divergent means at the specified path. -/
theorem witness :
    CompactSpace Ω ∧ Continuous shift ∧ Continuous bit ∧
    MeasurePreserving shift (law ν) (law ν) ∧
    (∀ A : Set Ω, MeasurableSet A → shift ⁻¹' A = A → law ν A = 0 ∨ law ν A = 1) ∧
    ¬ ∃ c, Tendsto avg atTop (𝓝 c) := by
  have cb : Continuous (fun b : Bool => if b then (1:ℝ) else 0) := continuous_of_discreteTopology
  refine ⟨inferInstance, by unfold shift; fun_prop, cb.comp (continuous_apply 0),
    preserves ν, zeroOne ν, ?_⟩
  rintro ⟨c, hc⟩
  have p : Tendsto (fun j : ℕ => (4:ℕ)^j-1) atTop atTop :=
    (tendsto_sub_atTop_nat 1).comp (tendsto_pow_atTop_atTop_of_one_lt (by decide))
  have p₁ : Tendsto (fun j : ℕ => 2*4^j-1) atTop atTop :=
    tendsto_atTop_mono (fun j => by omega) p
  have p₂ : Tendsto (fun j : ℕ => 4^(j+1)-1) atTop atTop :=
    tendsto_atTop_mono (fun j => by rw [pow_succ]; omega) p
  have lo : 1/2 ≤ c := ge_of_tendsto' (hc.comp p₁) fun j => (swing j).1.le
  have eq : c = 1/3 := tendsto_nhds_unique (hc.comp p₂)
    (tendsto_const_nhds.congr (fun j => (swing j).2.symm))
  linarith

/-- ana.ergodic.false-everywhere.witness, with the fair product measure. -/
theorem fairShift :
    ∃ p : Measure Bool, IsProbabilityMeasure p ∧ p {true} = 2⁻¹ ∧ p {false} = 2⁻¹ ∧
    ∃ μ : Measure Ω, μ = infinitePi (fun _ : ℕ => p) ∧ IsProbabilityMeasure μ ∧
    CompactSpace Ω ∧ TopologicalSpace.MetrizableSpace Ω ∧ Continuous shift ∧ Continuous bit ∧
    MeasurePreserving shift μ μ ∧
    (∀ A : Set Ω, MeasurableSet A → shift ⁻¹' A = A → μ A = 0 ∨ μ A = 1) ∧
    ¬ ∃ c, Tendsto avg atTop (𝓝 c) := by
  let p : Measure Bool := (2 : ℝ≥0∞)⁻¹ • (dirac false + dirac true)
  have hp : IsProbabilityMeasure p := by
    constructor
    simp [p]
    rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by simp)]
  obtain ⟨hc, hs, hb, h⟩ := witness p
  exact ⟨p, hp, by simp [p], by simp [p], law p, rfl, inferInstance,
    hc, inferInstance, hs, hb, h⟩

/-- ana.ergodic.false-everywhere.witness. Divergent first-bit averages form a null set. -/
theorem exceptional :
    law ν {x | ¬ ∃ c, Tendsto (mean shift bit x) atTop (𝓝 c)} = 0 := by
  have cb : Continuous (fun b : Bool => if b then (1:ℝ) else 0) := continuous_of_discreteTopology
  have mb : Measurable bit := (cb.comp (continuous_apply 0)).measurable
  have ib : Integrable bit (law ν) :=
    (integrable_const (1:ℝ)).mono' mb.aestronglyMeasurable (ae_of_all _ fun x => by
      unfold bit
      split <;> simp)
  obtain ⟨g, conv, _⟩ := birkhoff (preserves ν) ib
  exact ae_iff.mp (conv.mono fun x hx => ⟨g x, hx⟩)

/-- ana.ergodic.false-everywhere.witness, closing remark. On a nonempty compact
metric space, unique ergodicity is equivalent to common pointwise limits. -/
theorem uniqueCriterion {Y : Type*} [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    [MeasurableSpace Y] [BorelSpace Y] {T : Y → Y} (ht : Continuous T) :
    (∃! μ : Measure Y, MeasurePreserving T μ μ ∧ IsProbabilityMeasure μ) ↔
      ∀ f : Y → ℝ, Continuous f → ∃ c, ∀ x, Tendsto (mean T f x) atTop (𝓝 c) := by
  constructor
  · rintro ⟨μ,⟨_,hp⟩,unique⟩ f hf
    refine ⟨∫ y, f y ∂μ, fun x => ?_⟩
    let u (n : ℕ) := (empiricalMeasure T x n).toProbabilityMeasure
    have t : Tendsto u atTop (𝓝 (⟨μ,hp⟩ : ProbabilityMeasure Y)) := by
      apply tendsto_nhds_of_unique_mapClusterPt
      intro v hv
      have map : (v : Measure Y).map T = v := by
        apply ext_of_forall_integral_eq_of_IsFiniteMeasure
        intro g
        rw [integral_map ht.aemeasurable g.continuous.aestronglyMeasurable]
        apply ProbabilityMeasure.integral_comp_eq_integral_of_mapClusterPt ht hv (g := g)
        exact tendsto_integral_comp_sub_integral_empiricalMeasure_of_isBoundedUnder T x g
          (g.isBounded_range.subset (Set.range_comp_subset_range ..))
      exact Subtype.ext (unique v ⟨⟨ht.measurable,map⟩,inferInstance⟩)
    have d := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp t
      (BoundedContinuousFunction.mkOfCompact ⟨f,hf⟩)
    apply (tendsto_add_atTop_iff_nat 1).mp
    apply d.congr
    intro n
    change (∫ y, f y ∂empiricalMeasure T x n) = _
    rw [integral_empiricalMeasure_eq_birkhoffaverage, birkhoffAverage_apply_congr_ring
      (R := NNReal) (S := ℝ)]
    simp [birkhoffAverage, mean, smul_eq_mul, div_eq_inv_mul]
  · intro h
    obtain ⟨μ,hμ,_,pμ⟩ := exists_measurePreserving_probabilityMeasure ht
    refine ⟨μ,⟨hμ,pμ⟩,?_⟩
    rintro ν' ⟨hν,pν⟩
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro g
    obtain ⟨c,hc⟩ := h g g.continuous
    have eq (m : Measure Y) [IsProbabilityMeasure m] (hm : MeasurePreserving T m m) :
        (∫ x, g x ∂m) = c := by
      have ig : Integrable g m := g.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
      obtain ⟨l,hl,_,_,e,_⟩ := birkhoff hm ig
      have ec : l =ᵐ[m] (fun _ => c) :=
        hl.mono fun x hx => tendsto_nhds_unique hx (hc x)
      rw [← e, integral_congr_ae ec]
      simp
    exact (eq ν' hν).trans (eq μ hμ).symm

end Arche.Lessons.Ergodic.FalseEverywhere
