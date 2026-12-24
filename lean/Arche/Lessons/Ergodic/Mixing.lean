import Mathlib

open MeasureTheory Filter Set Function
open scoped ENNReal Topology
noncomputable section
namespace Arche.Lessons.Ergodic.Mixing

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X}

def Mix (T : X → X) (μ : Measure X) : Prop :=
  ∀ A B : Set X, MeasurableSet A → MeasurableSet B →
    Tendsto (fun n => μ.real (T^[n] ⁻¹' A ∩ B)) atTop (𝓝 (μ.real A * μ.real B))

/-- ana.ergodic.mixing.proof, step 1. -/
theorem zeroOne (h : Mix T μ) (A : Set X) (ha : MeasurableSet A) (hi : T ⁻¹' A = A) :
    μ A = 0 ∨ μ A = 1 := by
  have t := h A A ha ha
  have e (n : ℕ) : T^[n] ⁻¹' A = A := by rw [preimage_iterate_eq, iterate_fixed hi]
  simp only [e, inter_self] at t
  have eq : μ.real A = μ.real A * μ.real A := tendsto_nhds_unique tendsto_const_nhds t
  have d : μ.real A * (μ.real A - 1) = 0 := by linarith
  rcases mul_eq_zero.mp d with h0 | h1
  · left
    exact (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right (measure_ne_top _ _)
  · exact Or.inr ((ENNReal.toReal_eq_one_iff _).mp (sub_eq_zero.mp h1))

open scoped symmDiff

def DenseFamily (μ : Measure X) (C : Set (Set X)) : Prop :=
  ∀ A : Set X, MeasurableSet A → ∀ ε : ℝ, 0 < ε →
    ∃ k : ℕ, ∃ U : Fin k → Set X, (∀ i, U i ∈ C) ∧
      Pairwise (Disjoint on U) ∧ μ.real ((⋃ i, U i) ∆ A) < ε

lemma extendOne {C : Set (Set X)} (mc : ∀ U ∈ C, MeasurableSet U)
    (dense : DenseFamily μ C) (F : ℕ → X → X) (P : ℕ → Set X)
    (hf : ∀ n, MeasurePreserving (F n) μ μ) (hp : ∀ n, MeasurableSet (P n))
    (c : ℝ) (hc : 0 ≤ c) (hu : c ≤ 1)
    (test : ∀ U ∈ C, Tendsto (fun n => μ.real (F n ⁻¹' U ∩ P n)) atTop
      (𝓝 (μ.real U * c))) (A : Set X) (ha : MeasurableSet A) :
    Tendsto (fun n => μ.real (F n ⁻¹' A ∩ P n)) atTop (𝓝 (μ.real A * c)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨k, U, hU, d, small⟩ := dense A ha (ε/3) (by positivity)
  have m (i) := mc _ (hU i)
  have mv := MeasurableSet.iUnion m
  have t : Tendsto (fun n => μ.real (F n ⁻¹' (⋃ i, U i) ∩ P n)) atTop
      (𝓝 (μ.real (⋃ i, U i) * c)) := by
    have e (n : ℕ) : μ.real (F n ⁻¹' (⋃ i, U i) ∩ P n) =
        ∑ i, μ.real (F n ⁻¹' U i ∩ P n) := by
      rw [preimage_iUnion, iUnion_inter]
      apply measureReal_iUnion_fintype
      · intro i j hij
        exact Set.disjoint_left.mpr fun x hx hy => Set.disjoint_left.mp (d hij) hx.1 hy.1
      · exact fun i => ((m i).preimage (hf n).measurable).inter (hp n)
      · exact fun _ => measure_ne_top _ _
    simp_rw [e, measureReal_iUnion_fintype (μ := μ) d m (fun _ => measure_ne_top _ _), Finset.sum_mul]
    exact tendsto_finsetSum _ fun i _ => test _ (hU i)
  have b := abs_lt.mp ((abs_measureReal_sub_le_measureReal_symmDiff
    mv.nullMeasurableSet ha.nullMeasurableSet).trans_lt small)
  filter_upwards [Metric.tendsto_nhds.mp t (ε/3) (by positivity)] with n hn
  have p := abs_measureReal_sub_le_measureReal_symmDiff (μ := μ)
    (((mv.preimage (hf n).measurable).inter (hp n)).nullMeasurableSet)
    (((ha.preimage (hf n).measurable).inter (hp n)).nullMeasurableSet)
  rw [← inter_symmDiff_distrib_right, ← preimage_symmDiff] at p
  have q := p.trans (measureReal_mono inter_subset_left)
  rw [show μ.real (F n ⁻¹' ((⋃ i, U i) ∆ A)) = μ.real ((⋃ i, U i) ∆ A) from
    congrArg ENNReal.toReal ((hf n).measure_preimage (mv.symmDiff ha).nullMeasurableSet)] at q
  have r := abs_lt.mp (q.trans_lt small)
  rw [Real.dist_eq] at hn ⊢
  obtain ⟨l,u⟩ := abs_lt.mp hn
  apply abs_lt.mpr
  constructor <;> nlinarith

/-- ana.ergodic.mixing.proof, step 2. Extend from disjoint finite unions
by uniform control of the two errors, one variable at a time. -/
theorem approximation (ht : MeasurePreserving T μ μ) {C : Set (Set X)}
    (mc : ∀ U ∈ C, MeasurableSet U) (dense : DenseFamily μ C)
    (test : ∀ A ∈ C, ∀ B ∈ C, Tendsto (fun n => μ.real (T^[n] ⁻¹' A ∩ B)) atTop
      (𝓝 (μ.real A * μ.real B))) : Mix T μ := by
  have one (A : Set X) : μ.real A ≤ 1 :=
    (measureReal_mono (subset_univ A)).trans_eq probReal_univ
  intro A B ha hb
  have first (V) (hv : V ∈ C) := extendOne mc dense (fun n => T^[n]) (fun _ => V)
    ht.iterate (fun _ => mc V hv) _ measureReal_nonneg (one V)
    (fun U hu => test U hu V hv) A ha
  have second := extendOne mc dense (fun _ => id) (fun n => T^[n] ⁻¹' A)
    (fun _ => MeasurePreserving.id μ) (fun n => ha.preimage (ht.iterate n).measurable)
    _ measureReal_nonneg (one A) (by
      intro U hu
      simpa only [preimage_id, inter_comm U, mul_comm (μ.real U)] using first U hu) B hb
  simpa only [preimage_id, inter_comm B, mul_comm (μ.real B)] using second

open Metric
abbrev Circle := UnitAddCircle
def D (x : Circle) := 2 • x

lemma iterateD (n : ℕ) (x : Circle) : D^[n] x = (2^n : ℕ) • x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply, ih, pow_succ, mul_smul]; rfl

def rep (x : Circle) : ℝ := AddCircle.equivIoc 1 0 x

lemma repMem (x : Circle) : rep x ∈ Ioc (0:ℝ) 1 := by
  simpa [rep] using (AddCircle.equivIoc 1 0 x).property

def cell (m : ℕ) (j : Fin (2^m)) : Set Circle :=
  rep ⁻¹' Ioc ((j.val:ℝ) / 2^m) ((j.val+1:ℝ) / 2^m)

lemma cellMeas (m : ℕ) (j : Fin (2^m)) : MeasurableSet (cell m j) :=
  measurableSet_Ioc.preimage
    (measurable_subtypeVal.comp (AddCircle.measurableEquivIoc 1 0).measurable)

lemma cover (m : ℕ) : (⋃ j, cell m j) = univ := by
  apply eq_univ_of_forall
  intro x
  obtain ⟨hl,hu⟩ := repMem x
  let y := rep x * 2^m
  have yp : 0 < y := by unfold y; positivity
  have ub : ⌈y⌉₊ ≤ 2^m := by
    rw [Nat.ceil_le]
    push_cast
    exact mul_le_of_le_one_left (by positivity) hu
  have cp := Nat.ceil_pos.mpr yp
  let j : Fin (2^m) := ⟨⌈y⌉₊-1, by omega⟩
  have e : j.val+1 = ⌈y⌉₊ := by unfold j; simp; omega
  apply mem_iUnion.mpr
  refine ⟨j, ?_⟩
  change (j.val:ℝ)/2^m < rep x ∧ rep x ≤ (j.val+1:ℝ)/2^m
  rw [div_lt_iff₀ (by positivity), le_div_iff₀ (by positivity)]
  exact ⟨Nat.lt_ceil.mp (by omega : j.val < ⌈y⌉₊), by
    have := Nat.le_ceil y
    rw [← e] at this
    push_cast at this
    exact this⟩

lemma pieces (m : ℕ) : Pairwise (Disjoint on cell m) := by
  intro i j h
  apply Set.disjoint_left.mpr
  intro x hx hy
  have sep (a b : Fin (2^m)) (ha : x ∈ cell m a) (hb : x ∈ cell m b) : b.val ≤ a.val := by
    by_contra! p
    have e : (a.val:ℝ)+1 ≤ b.val := by exact_mod_cast p
    exact hb.1.not_ge (ha.2.trans (div_le_div_of_nonneg_right e (by positivity)))
  exact h (Fin.ext (le_antisymm (sep j i hy hx) (sep i j hx hy)))

lemma cellMass (m : ℕ) (j : Fin (2^m)) {A : Set Circle} (ha : MeasurableSet A) :
    volume.real (D^[m] ⁻¹' A ∩ cell m j) = (2^m : ℝ)⁻¹ * volume.real A := by
  let a := (j.val:ℝ) / 2^m
  let b := (j.val+1:ℝ) / 2^m
  have ab : a ≤ b := by unfold a b; gcongr; linarith
  have sub : Ioc a b ⊆ Ioc (0:ℝ) (0+1) := by
    apply Ioc_subset_Ioc (by unfold a; positivity)
    unfold b
    rw [zero_add, div_le_iff₀ (by positivity), one_mul]
    exact_mod_cast j.isLt
  have md : Measurable (D^[m]) := by
    apply Measurable.iterate
    unfold D
    fun_prop
  have meas := (ha.preimage md).inter (cellMeas m j)
  let F : ℝ → ℝ := fun t => A.indicator 1 (t : Circle)
  rw [← integral_indicator_one meas, ← UnitAddCircle.integral_preimage 0]
  calc
    _ = ∫ t in Ioc a b, F (2^m * t) := by
      rw [← Set.inter_eq_self_of_subset_left sub, ← Measure.restrict_restrict measurableSet_Ioc,
        ← integral_indicator (measurableSet_Ioc (a := a) (b := b))]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have e : rep t = t := AddCircle.equivIoc_coe_of_mem ht
      have d : D^[m] (t : Circle) = ((2^m * t : ℝ) : Circle) := by
        rw [iterateD, ← AddCircle.coe_nsmul, nsmul_eq_mul]
        push_cast
        rfl
      have ec : (t : Circle) ∈ cell m j ↔ t ∈ Ioc a b := by
        change rep t ∈ Ioc a b ↔ _
        rw [e]
      change (D^[m] ⁻¹' A ∩ cell m j).indicator (1 : Circle → ℝ) (t : Circle) =
        (Ioc a b).indicator (fun z => F (2^m*z)) t
      by_cases h : t ∈ Ioc a b
      · rw [indicator_of_mem h]
        by_cases k : ((2^m*t : ℝ) : Circle) ∈ A
        · rw [indicator_of_mem (show (t : Circle) ∈ D^[m] ⁻¹' A ∩ cell m j from
            ⟨by rw [mem_preimage, d]; exact k, ec.mpr h⟩)]
          exact (indicator_of_mem k (1 : Circle → ℝ)).symm
        · rw [indicator_of_notMem (show (t : Circle) ∉ D^[m] ⁻¹' A ∩ cell m j from
            fun w => k (d ▸ (show D^[m] (t : Circle) ∈ A from w.1)))]
          exact (indicator_of_notMem k (1 : Circle → ℝ)).symm
      · rw [indicator_of_notMem h, indicator_of_notMem (show (t : Circle) ∉ D^[m] ⁻¹' A ∩ cell m j from
          fun w => h (ec.mp w.2))]
    _ = _ := by
      rw [← intervalIntegral.integral_of_le ab,
        intervalIntegral.integral_comp_mul_left F (by positivity : (2:ℝ)^m ≠ 0),
        show 2^m*a = j.val by unfold a; field_simp,
        show 2^m*b = (j.val:ℝ)+1 by unfold b; field_simp,
        intervalIntegral.integral_of_le (by linarith), smul_eq_mul]
      unfold F
      rw [UnitAddCircle.integral_preimage, integral_indicator_one ha]

lemma preservesD : MeasurePreserving D volume volume := by
  have md : Measurable D := by unfold D; fun_prop
  refine ⟨md, ?_⟩
  ext A ha
  rw [Measure.map_apply md ha]
  apply (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp
  have e : (⋃ j, D ⁻¹' A ∩ cell 1 j) = D ⁻¹' A := by rw [← inter_iUnion, cover, inter_univ]
  have d : Pairwise (Disjoint on fun j => D ⁻¹' A ∩ cell 1 j) := by
    intro i j h
    exact (pieces 1 h).mono inter_subset_right inter_subset_right
  have p := measureReal_iUnion_fintype (μ := volume) d
    (fun i => (ha.preimage md).inter (cellMeas 1 i)) (fun _ => measure_ne_top _ _)
  rw [e] at p
  have v (j) := cellMass 1 j ha
  simp only [iterate_one] at v
  rw [p]
  simp only [v, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

lemma short (m : ℕ) (j : Fin (2^m)) {x y : Circle} (hx : x ∈ cell m j) (hy : y ∈ cell m j) :
    dist x y ≤ 1 / (2:ℝ)^m := by
  have e : |rep x - rep y| ≤ 1 / (2:ℝ)^m := by
    have d : ((j.val:ℝ)+1) / 2^m = (j.val:ℝ) / 2^m + 1/2^m := add_div _ _ _
    apply abs_le.mpr
    constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]
  rw [dist_eq_norm]
  by_cases h : |rep x - rep y| ≤ |(1:ℝ)| / 2
  · have eq := (AddCircle.norm_coe_eq_abs_iff (1:ℝ) (by norm_num)).mpr h
    rw [AddCircle.coe_sub] at eq
    simp only [rep, AddCircle.coe_equivIoc] at eq
    exact eq.le.trans e
  · exact (AddCircle.norm_le_half_period 1 (by norm_num)).trans ((le_of_not_ge h).trans e)

def family : Set (Set Circle) := {V | ∃ m j, V = cell m j}

lemma dense : DenseFamily volume family := by
  classical
  intro A ha ε he
  have hp := ENNReal.ofReal_pos.mpr (show 0 < ε/2 by positivity)
  obtain ⟨K, ka, ck, sk⟩ := ha.exists_isCompact_sdiff_lt (measure_ne_top volume A) hp.ne'
  obtain ⟨U, au, ou, _, su⟩ := ha.exists_isOpen_sdiff_lt (measure_ne_top volume A) hp.ne'
  obtain ⟨δ, dp, sub⟩ := ck.exists_thickening_subset_open ou (ka.trans au)
  have lim : Tendsto (fun m : ℕ => 1 / (2:ℝ)^m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  obtain ⟨m, hm⟩ := (lim.eventually (gt_mem_nhds dp)).exists
  let I := {j : Fin (2^m) // (cell m j ∩ K).Nonempty}
  let e := (Fintype.equivFin I).symm
  let V (i) := cell m (e i).val
  have kv : K ⊆ ⋃ i, V i := by
    intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp (show x ∈ ⋃ j, cell m j by rw [cover]; trivial)
    let i : I := ⟨j,x,hj,hx⟩
    exact mem_iUnion.mpr ⟨e.symm i, by simpa [V,i] using hj⟩
  have vu : (⋃ i, V i) ⊆ U := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    obtain ⟨y,hy,hk⟩ := (e i).property
    exact sub (mem_thickening_iff.mpr ⟨y,hk,(short _ _ hi hy).trans_lt hm⟩)
  refine ⟨_, V, fun i => ⟨m,_,rfl⟩, ?_, ?_⟩
  · intro i j h
    exact pieces m (show (e i).val ≠ (e j).val from fun z => h (e.injective (Subtype.ext z)))
  · have incl : (⋃ i, V i) ∆ A ⊆ (U \ A) ∪ (A \ K) := by
      intro x hx
      rw [mem_symmDiff] at hx
      exact hx.imp (fun h => ⟨vu h.1,h.2⟩) (fun h => ⟨h.1,fun k => h.2 (kv k)⟩)
    have r := (measureReal_mono (μ := volume) incl).trans (measureReal_union_le _ _)
    have ku := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top sk
    have uu := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top su
    rw [ENNReal.toReal_ofReal (by positivity)] at ku uu
    unfold Measure.real at *
    linarith

/-- ana.ergodic.mixing.proof, step 3. Doubling preserves length and mixes. -/
theorem doubling : MeasurePreserving D volume volume ∧ Mix D volume := by
  have : IsProbabilityMeasure (volume : Measure Circle) := ⟨UnitAddCircle.measure_univ⟩
  refine ⟨preservesD, approximation preservesD ?_ dense ?_⟩
  · rintro _ ⟨m,j,rfl⟩
    exact cellMeas m j
  · rintro A ⟨a,i,rfl⟩ B ⟨b,j,rfl⟩
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop b] with n hn
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
    have h := preservesD.iterate k
    have m := cellMeas a i
    have p := cellMass b j (m.preimage h.measurable)
    have v := cellMass b j MeasurableSet.univ
    simp only [preimage_univ, univ_inter, probReal_univ, mul_one] at v
    rw [add_comm, iterate_add, preimage_comp, p, v, mul_comm]
    rw [show volume.real (D^[k] ⁻¹' cell a i) = volume.real (cell a i) from
      congrArg ENNReal.toReal (h.measure_preimage m.nullMeasurableSet)]

/-- ana.ergodic.mixing.proof, step 4. A half-circle returns almost to itself. -/
theorem rotation (α : Circle) : ¬ Mix (fun x => x + α) volume := by
  intro h
  let R (x : Circle) := x + α
  have it (n : ℕ) (x : Circle) : R^[n] x = x + n • α := by
    induction n with
    | zero => simp
    | succ n ih => rw [iterate_succ_apply', ih, succ_nsmul, ← add_assoc]
  let S := closedBall (0 : Circle) (1/4)
  have size (r : ℝ) (hr : 0 ≤ r) (hu : 2*r ≤ 1) :
      volume.real (closedBall (0 : Circle) r) = 2*r := by
    rw [Measure.real, AddCircle.volume_closedBall, min_eq_right hu, ENNReal.toReal_ofReal
      (by positivity)]
  have hs : volume.real S = 1/2 := by unfold S; rw [size _ (by norm_num) (by norm_num)]; norm_num
  have t := h S S measurableSet_closedBall measurableSet_closedBall
  rw [hs] at t
  obtain ⟨N,hN⟩ := eventually_atTop.1 (t.eventually (gt_mem_nhds
    (by norm_num : (1:ℝ)/2*(1/2) < 3/8)))
  obtain ⟨z,φ,hφ,c⟩ := CompactSpace.tendsto_subseq (fun n : ℕ => n • α)
  obtain ⟨i,hi⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp c (1/32) (by norm_num))
  let j := i+N
  let n := φ j - φ i
  have bn : N ≤ n := by
    have e : φ i + N ≤ φ (i+N) := by
      clear hN n j
      induction N with
      | zero => simp
      | succ k ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hφ (Nat.lt_succ_self _)))
    unfold n j
    omega
  have near : ‖n • α‖ < 1/16 := by
    have le : φ i ≤ φ j := hφ.monotone (by unfold j; omega)
    have e : n • α = φ j • α - φ i • α := by
      rw [eq_sub_iff_add_eq, ← add_smul, Nat.sub_add_cancel le]
    rw [e, ← dist_eq_norm]
    have r := hi j (by unfold j; omega)
    have s := hi i le_rfl
    simp only [comp_apply] at r s
    linarith [dist_triangle_right (φ j • α) (φ i • α) z]
  have sub : closedBall (0 : Circle) (3/16) ⊆ R^[n] ⁻¹' S ∩ S := by
    intro x hx
    rw [mem_closedBall, dist_zero_right] at hx
    rw [mem_inter_iff, mem_preimage, it]
    unfold S
    simp only [mem_closedBall, dist_zero_right]
    constructor <;> linarith [norm_add_le x (n • α)]
  have v := measureReal_mono (μ := volume) sub
  rw [size _ (by norm_num) (by norm_num)] at v
  exact (hN n bn).not_ge (le_trans (by norm_num : (3:ℝ)/8 ≤ 2*(3/16)) v)

end Arche.Lessons.Ergodic.Mixing
