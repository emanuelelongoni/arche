import Arche.Lessons.Next.N14Ergodic.Stretching
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Regular

/-! The arcs `[j/n, (j+1)/n)` of the circle and the maps `x ↦ b x`: the map `x ↦ n x` stretches such
an arc evenly over the circle, and disjoint unions of the arcs with `n = b ^ m` approximate every
Borel set. Used for doubling in `Parabola` and for tripling in `Divide`. -/

open MeasureTheory Set Function Metric Filter
open scoped symmDiff Topology

namespace Arche.Lessons.Next.N14Ergodic.Arcs

open Stretching

/-- The representative in `[0, 1)`. -/
noncomputable def rep (x : UnitAddCircle) : ℝ := AddCircle.equivIco 1 0 x

lemma rep_mem (x : UnitAddCircle) : rep x ∈ Ico (0 : ℝ) 1 := by
  simpa [rep] using (AddCircle.equivIco 1 0 x).property

lemma coe_rep (x : UnitAddCircle) : (rep x : UnitAddCircle) = x := AddCircle.coe_equivIco

lemma rep_coe {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : rep (t : UnitAddCircle) = t :=
  AddCircle.equivIco_coe_of_mem (by simpa using ht)

lemma measurable_rep : Measurable rep :=
  measurable_subtypeVal.comp (AddCircle.measurableEquivIco 1 0).measurable

/-- The arc `[j/n, (j+1)/n)`. -/
noncomputable def arc (n j : ℕ) : Set UnitAddCircle := rep ⁻¹' Ico ((j : ℝ) / n) ((j + 1 : ℝ) / n)

lemma measurableSet_arc (n j : ℕ) : MeasurableSet (arc n j) := measurable_rep measurableSet_Ico

lemma mem_arc {n : ℕ} (hn : 0 < n) (j : ℕ) (x : UnitAddCircle) : x ∈ arc n j ↔ ⌊rep x * n⌋₊ = j := by
  have h : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Nat.floor_eq_iff (mul_nonneg (rep_mem x).1 h.le), arc, mem_preimage, mem_Ico,
    div_le_iff₀ h, lt_div_iff₀ h]

lemma arc_disjoint {n : ℕ} (hn : 0 < n) {i j : ℕ} (h : i ≠ j) : Disjoint (arc n i) (arc n j) :=
  disjoint_left.2 fun x hi hj => h (((mem_arc hn i x).1 hi).symm.trans ((mem_arc hn j x).1 hj))

lemma index_lt {n : ℕ} (hn : 0 < n) (x : UnitAddCircle) : ⌊rep x * n⌋₊ < n := by
  have h : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Nat.floor_lt (mul_nonneg (rep_mem x).1 h.le)]
  nlinarith [(rep_mem x).2]

/-- The map `x ↦ n x` stretches the arc evenly over the whole circle: substitute `s = n t`. -/
lemma stretch {n : ℕ} (hn : 0 < n) {j : ℕ} (hj : j < n) {A : Set UnitAddCircle}
    (hA : MeasurableSet A) :
    volume ((fun x : UnitAddCircle => n • x) ⁻¹' A ∩ arc n j) = ENNReal.ofReal (1 / n) * volume A := by
  have h : (0 : ℝ) < n := by exact_mod_cast hn
  have hm : MeasurableSet ((fun x : UnitAddCircle => n • x) ⁻¹' A ∩ arc n j) :=
    (hA.preimage (by fun_prop)).inter (measurableSet_arc n j)
  rw [AddCircle.add_projection_respects_measure 1 0 hm, AddCircle.add_projection_respects_measure 1 j hA,
    one_div, ← abs_of_pos (inv_pos.2 h), ← Real.volume_preimage_mul_left h.ne']
  apply measure_congr
  have hc : ({0, 1, (j : ℝ) / n, (j + 1 : ℝ) / n} : Set ℝ).Countable := by simp
  filter_upwards [hc.ae_notMem volume] with t ht
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at ht
  obtain ⟨h0, h1, h2, h3⟩ := ht
  have hj1 : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
  change ((n • (t : UnitAddCircle) ∈ A ∧ (t : UnitAddCircle) ∈ arc n j) ∧ t ∈ Ioc (0 : ℝ) (0 + 1)) ↔
    (((n * t : ℝ) : UnitAddCircle) ∈ A ∧ (n * t) ∈ Ioc (j : ℝ) (j + 1))
  have e : n • (t : UnitAddCircle) = ((n * t : ℝ) : UnitAddCircle) := by
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
  rw [e]
  constructor
  · rintro ⟨⟨ha, hb⟩, hc, hd⟩
    have : t < 1 := lt_of_le_of_ne (by linarith) h1
    rw [arc, mem_preimage, rep_coe ⟨hc.le, this⟩, mem_Ico, div_le_iff₀ h, lt_div_iff₀ h] at hb
    refine ⟨ha, lt_of_le_of_ne (by linarith) fun q => h2 ?_, by linarith⟩
    rw [q]; field_simp
  · rintro ⟨ha, hb, hc⟩
    have p : 0 < t := by
      have : (0 : ℝ) < n * t := lt_of_le_of_lt j.cast_nonneg hb
      exact (pos_iff_pos_of_mul_pos this).1 h
    have q : t < 1 := lt_of_le_of_ne (by nlinarith) h1
    refine ⟨⟨ha, ?_⟩, p, by linarith⟩
    rw [arc, mem_preimage, rep_coe ⟨p.le, q⟩, mem_Ico, div_le_iff₀ h, lt_div_iff₀ h]
    refine ⟨by linarith, lt_of_le_of_ne (by linarith) fun q => h3 ?_⟩
    rw [← q]; field_simp

instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩

/-- The arc has the length `1/n`. -/
lemma length {n : ℕ} (hn : 0 < n) {j : ℕ} (hj : j < n) :
    volume (arc n j) = ENNReal.ofReal (1 / n) := by
  simpa using stretch hn hj MeasurableSet.univ

/-- The preimage of a set consists of `n` pieces, each with the `n`-th part of the length. -/
lemma preserves {n : ℕ} (hn : 0 < n) :
    MeasurePreserving (fun x : UnitAddCircle => n • x) volume volume := by
  have md : Measurable (fun x : UnitAddCircle => n • x) := by fun_prop
  refine ⟨md, ?_⟩
  ext A hA
  have h : (0 : ℝ) < n := by exact_mod_cast hn
  have e : (fun x : UnitAddCircle => n • x) ⁻¹' A =
      ⋃ j ∈ Finset.range n, (fun x : UnitAddCircle => n • x) ⁻¹' A ∩ arc n j := by
    ext x
    simp only [mem_iUnion, mem_inter_iff, Finset.mem_range]
    exact ⟨fun hx => ⟨_, index_lt hn x, hx, (mem_arc hn _ x).2 rfl⟩, fun ⟨_, _, hx, _⟩ => hx⟩
  rw [Measure.map_apply md hA, e, measure_biUnion_finset
    (fun i _ j _ hij => (arc_disjoint hn hij).mono inter_subset_right inter_subset_right)
    (fun j _ => (md hA).inter (measurableSet_arc n j)),
    Finset.sum_congr rfl fun j hj => stretch hn (Finset.mem_range.1 hj) hA, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul h.le, mul_one_div_cancel h.ne', ENNReal.ofReal_one, one_mul]

lemma short {n : ℕ} (j : ℕ) {x y : UnitAddCircle} (hx : x ∈ arc n j) (hy : y ∈ arc n j) :
    dist x y ≤ 1 / n := by
  have d : ((j : ℝ) + 1) / n = (j : ℝ) / n + 1 / n := add_div _ _ _
  have e : |rep x - rep y| ≤ 1 / n := abs_le.2 ⟨by linarith [hx.1, hx.2, hy.1, hy.2],
    by linarith [hx.1, hx.2, hy.1, hy.2]⟩
  rw [dist_eq_norm, ← coe_rep x, ← coe_rep y, ← AddCircle.coe_sub]
  exact QuotientAddGroup.norm_mk_le_norm.trans e

/-- The arcs `[j/b^m, (j+1)/b^m)`. -/
def arcs (b : ℕ) : Set (Set UnitAddCircle) := {J | ∃ m j, j < b ^ m ∧ J = arc (b ^ m) j}

/-- Disjoint unions of the arcs approximate every Borel set, since length is regular: take the arcs
that meet a compact subset of it. -/
lemma approximates {b : ℕ} (hb : 1 < b) : Approximates volume (arcs b) := by
  classical
  intro A ha ε he
  have hp := ENNReal.ofReal_pos.mpr (show 0 < ε / 2 by positivity)
  obtain ⟨K, ka, ck, sk⟩ := ha.exists_isCompact_sdiff_lt (measure_ne_top volume A) hp.ne'
  obtain ⟨U, au, ou, _, su⟩ := ha.exists_isOpen_sdiff_lt (measure_ne_top volume A) hp.ne'
  obtain ⟨δ, dp, sub⟩ := ck.exists_thickening_subset_open ou (ka.trans au)
  have hb' : (1 : ℝ) < b := by exact_mod_cast hb
  obtain ⟨m, hm⟩ := ((tendsto_const_nhds.div_atTop
    (tendsto_pow_atTop_atTop_of_one_lt hb')).eventually (gt_mem_nhds dp)).exists (f := atTop)
    (p := fun m : ℕ => (1 : ℝ) / (b : ℝ) ^ m < δ)
  have hn : 0 < b ^ m := by positivity
  let F := ((Finset.range (b ^ m)).filter fun j => (arc (b ^ m) j ∩ K).Nonempty).image (arc (b ^ m))
  have mF {J} : J ∈ F ↔ ∃ j, (j < b ^ m ∧ (arc (b ^ m) j ∩ K).Nonempty) ∧ arc (b ^ m) j = J := by
    simp [F]
  refine ⟨F, ?_, ?_, ?_⟩
  · intro J hJ
    obtain ⟨j, hj, rfl⟩ := mF.1 hJ
    exact ⟨m, j, hj.1, rfl⟩
  · intro J hJ L hL h
    obtain ⟨i, -, rfl⟩ := mF.1 hJ
    obtain ⟨j, -, rfl⟩ := mF.1 hL
    exact arc_disjoint hn fun q => h (by rw [q])
  · have kv : K ⊆ ⋃ J ∈ F, J := fun x hx => mem_iUnion₂.2 ⟨_, mF.2 ⟨_, ⟨index_lt hn x, x,
      (mem_arc hn _ x).2 rfl, hx⟩, rfl⟩, (mem_arc hn _ x).2 rfl⟩
    have vu : (⋃ J ∈ F, J) ⊆ U := by
      intro x hx
      obtain ⟨J, hJ, hxJ⟩ := mem_iUnion₂.1 hx
      obtain ⟨j, ⟨-, y, hy, hk⟩, rfl⟩ := mF.1 hJ
      refine sub (mem_thickening_iff.2 ⟨y, hk, (short j hxJ hy).trans_lt ?_⟩)
      push_cast
      exact hm
    have incl : A ∆ (⋃ J ∈ F, J) ⊆ (U \ A) ∪ (A \ K) := by
      rintro x (h | h)
      · exact Or.inr ⟨h.1, fun k => h.2 (kv k)⟩
      · exact Or.inl ⟨vu h.1, h.2⟩
    have r := (measureReal_mono (μ := volume) incl).trans (measureReal_union_le _ _)
    have ku := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top sk
    have uu := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top su
    rw [ENNReal.toReal_ofReal (by positivity)] at ku uu
    unfold Measure.real at *
    linarith

lemma iterate (b m : ℕ) (x : UnitAddCircle) : (fun x : UnitAddCircle => b • x)^[m] x = b ^ m • x := by
  induction m with
  | zero => simp
  | succ m ih => rw [iterate_succ_apply', ih, pow_succ', mul_smul]

/-- The map `x ↦ b x` on the circle is ergodic for length if `b ≥ 2`. -/
theorem ergodic {b : ℕ} (hb : 1 < b) : ZeroOne (fun x : UnitAddCircle => b • x) volume := by
  refine stretching (preserves (by omega)) (arcs b) ?_ 1 one_pos (approximates hb) ?_
  · rintro _ ⟨m, j, -, rfl⟩
    exact measurableSet_arc _ _
  · rintro _ ⟨m, j, hj, rfl⟩
    have hn : 0 < b ^ m := pow_pos (by omega) m
    refine ⟨m, fun B hB => le_of_eq ?_⟩
    have e : (fun x : UnitAddCircle => b • x)^[m] = fun x => b ^ m • x := funext (iterate b m)
    rw [e, Measure.real, Measure.real, Measure.real, stretch hn hj hB, length hn hj, ENNReal.toReal_mul]
    ring

end Arche.Lessons.Next.N14Ergodic.Arcs
