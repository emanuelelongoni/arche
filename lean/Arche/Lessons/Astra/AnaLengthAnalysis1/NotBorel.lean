import Arche.Lessons.LebesgueMeasure.Staircase
import Arche.Lessons.Astra.AnaLengthAnalysis1.Vitali

namespace Arche.Lessons.Astra.AnaLengthAnalysis1.NotBorel
open Set MeasureTheory Filter Topology Real
open Arche.Lessons.LebesgueMeasure.Staircase
noncomputable section

/-- The increasing change of coordinates built from the Cantor staircase. -/
def g (x : ℝ) : ℝ := x + stair x

lemma continuous_g : ContinuousOn g (Icc 0 1) :=
  continuousOn_id.add witness.1

lemma strict_g : StrictMonoOn g (Icc 0 1) :=
  fun _ hx _ hy h => add_lt_add_of_lt_of_le h (witness.2.1 hx hy h.le)

lemma onto : g '' Icc 0 1 = Icc 0 2 := by
  rw [continuous_g.image_Icc_of_monotoneOn zero_le_one strict_g.monotoneOn]
  norm_num [g, witness.2.2.2.1,witness.2.2.2.2.1]

def changeCoordinates : Icc (0:ℝ) 1 ≃ₜ Icc (0:ℝ) 2 :=
  let f : Icc (0:ℝ) 1 → Icc (0:ℝ) 2 :=
    fun x => ⟨g x, onto ▸ mem_image_of_mem g x.property⟩
  let st : StrictMono f := fun x y h => strict_g x.property y.property h
  let sur : Function.Surjective f := by
    intro y
    obtain ⟨x,hx,h⟩ := (show y.val ∈ g '' Icc 0 1 by rw [onto]; exact y.property)
    exact ⟨⟨x,hx⟩,Subtype.ext h⟩
  (st.orderIsoOfSurjective f sur).toHomeomorph

lemma coordinates (x : Icc (0:ℝ) 1) : (changeCoordinates x).val = g x := rfl

/- The self-similarity computation and the local constancy argument below
adapt the private lemmas of Arche.Lessons.LebesgueMeasure.Staircase. -/
lemma nullCantor : volume cantorSet = 0 := by
  let part (c : ℝ) := (fun x : ℝ => 3*x) ⁻¹' ((fun y => y + c) ⁻¹' cantorSet)
  have scale (c : ℝ) : volume.real (part c) = volume.real cantorSet / 3 := by
    unfold part
    rw [measureReal_def, Real.volume_preimage_mul_left (by norm_num),
      measure_preimage_add_right, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
    norm_num [measureReal_def]
    ring
  have sub : cantorSet ⊆ part 0 ∪ part (-2) := by
    intro x hx
    rw [cantorSet_eq_union_halves] at hx
    rcases hx with ⟨y,hy,rfl⟩ | ⟨y,hy,rfl⟩
    · left
      change 3*(y/3)+0 ∈ cantorSet
      convert hy using 1
      ring
    · right
      change 3*((2+y)/3)+ -2 ∈ cantorSet
      convert hy using 1
      ring
  have h := measure_union_le (μ := volume) (part 0) (part (-2))
  have fin (c : ℝ) : volume (part c) ≠ ⊤ := by
    unfold part
    rw [Real.volume_preimage_mul_left (by norm_num),measure_preimage_add_right]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top isCompact_cantorSet.measure_lt_top.ne
  have m := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨fin 0,fin (-2)⟩)
    ((measure_mono sub).trans h)
  rw [ENNReal.toReal_add (fin _) (fin _)] at m
  change volume.real cantorSet ≤ volume.real (part 0) + volume.real (part (-2)) at m
  rw [scale,scale] at m
  exact ((ENNReal.toReal_eq_zero_iff _).mp (show volume.real cantorSet = 0 by
    linarith [measureReal_nonneg (μ := volume) (s := cantorSet)])).resolve_right
      isCompact_cantorSet.measure_lt_top.ne

def level (u : ℝ) : Set ℝ := {x | x ∉ cantorSet ∧ stair x = u}

lemma open_level (u : ℝ) : IsOpen (level u) := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨hx,rfl⟩
  obtain ⟨l,r,hx',hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (isClosed_cantorSet.isOpen_compl.mem_nhds hx)
  filter_upwards [isOpen_Ioo.mem_nhds hx'] with y hy
  refine ⟨hs hy, ?_⟩
  suffices vals y = vals x by simp [stair,this]
  unfold vals
  congr 1
  ext u
  have mem : posn u ∈ cantorSet := ofDigits_zero_two_sequence_mem_cantorSet
    (by intro i; unfold tern; split <;> decide)
  have out : posn u ∉ Ioo l r := fun h => hs h mem
  simp only [mem_ofPred_eq,mem_Ioo] at *
  grind

lemma few : (stair '' cantorSetᶜ).Countable := by
  have h : (stair '' cantorSetᶜ).PairwiseDisjoint level := by
    intro u _ v _ hne
    exact Set.disjoint_left.mpr fun _ hu hv => hne (hu.2.symm.trans hv.2)
  apply h.countable_of_nonempty_interior
  rintro _ ⟨x,hx,rfl⟩
  rw [(open_level _).interior_eq]
  exact ⟨x,hx,rfl⟩

def piece (u : ℝ) := Icc 0 1 ∩ level u

lemma piece_meas (u : ℝ) : MeasurableSet (piece u) :=
  measurableSet_Icc.inter (open_level u).measurableSet

lemma piece_image (u : ℝ) : g '' piece u = (fun y => y + -u) ⁻¹' piece u := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    change g x + -u ∈ piece u
    rwa [g,hx.2.2,add_neg_cancel_right]
  · intro hy
    change y + -u ∈ piece u at hy
    exact ⟨_,hy,by rw [g,hy.2.2,neg_add_cancel_right]⟩

lemma unchanged : volume (g '' (Icc 0 1 \ cantorSet)) = volume (Icc 0 1 \ cantorSet) := by
  have decomp : Icc (0:ℝ) 1 \ cantorSet = ⋃ u ∈ stair '' cantorSetᶜ, piece u := by
    ext x
    exact ⟨fun h => mem_iUnion₂.mpr ⟨stair x,⟨x,h.2,rfl⟩,h.1,h.2,rfl⟩,
      fun h => by obtain ⟨_,_,hx⟩ := mem_iUnion₂.mp h; exact ⟨hx.1,hx.2.1⟩⟩
  have dis : (stair '' cantorSetᶜ).PairwiseDisjoint piece := by
    intro u _ v _ hne
    exact Set.disjoint_left.mpr fun _ hu hv => hne (hu.2.2.symm.trans hv.2.2)
  have dis' : (stair '' cantorSetᶜ).PairwiseDisjoint (fun u => g '' piece u) := by
    intro u hu v hv hne
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    have e := strict_g.injOn hy.1 hx.1 he
    exact Set.disjoint_left.mp (dis hu hv hne) hx (e ▸ hy)
  have im (u : ℝ) : MeasurableSet (g '' piece u) := by
    rw [piece_image]
    exact (piece_meas u).preimage (by fun_prop)
  rw [decomp]
  simp_rw [image_iUnion]
  rw [measure_biUnion few dis' (fun u _ => im u),
    measure_biUnion few dis (fun u _ => piece_meas u)]
  apply tsum_congr
  intro u
  rw [piece_image, measure_preimage_add_right]

lemma blown_up : volume (g '' cantorSet) = 1 := by
  have hc := cantorSet_subset_unitInterval
  have sub : g '' cantorSet ⊆ Icc 0 2 := by
    rw [← onto]
    exact image_mono hc
  have meas := isClosed_cantorSet.measurableSet.image_of_continuousOn_injOn
    (continuous_g.mono hc) (strict_g.injOn.mono hc)
  have he : volume.real (g '' (Icc 0 1 \ cantorSet)) = volume.real (Icc 0 1 \ cantorSet) :=
    congrArg ENNReal.toReal unchanged
  rw [strict_g.injOn.image_sdiff, inter_eq_self_of_subset_right hc, onto,
    measureReal_sdiff sub meas, measureReal_sdiff hc isClosed_cantorSet.measurableSet,
    Real.volume_real_Icc_of_le (by norm_num), Real.volume_real_Icc_of_le zero_le_one,
    show volume.real cantorSet = 0 by simp [measureReal_def,nullCantor]] at he
  have e : volume.real (g '' cantorSet) = 1 := by linarith
  have fin : volume (g '' cantorSet) ≠ ⊤ := (measure_mono sub).trans_lt measure_Icc_lt_top |>.ne
  rw [← ENNReal.ofReal_toReal fin]
  change ENNReal.ofReal (volume.real (g '' cantorSet)) = _
  rw [e, ENNReal.ofReal_one]

/-- Pull a nonmeasurable subset of the image back into the null Cantor set.
The homeomorphism carries Borel sets to Borel sets. -/
theorem pullback :
    ∃ N ⊆ cantorSet, volume N = 0 ∧ volume.toOuterMeasure.IsCaratheodory N ∧
      ¬ MeasurableSet N ∧ ¬ volume.toOuterMeasure.IsCaratheodory (g '' N) := by
  obtain ⟨W,hW,hn⟩ := Vitali.inside (show 0 < volume (g '' cantorSet) by rw [blown_up]; simp)
  let N := cantorSet ∩ g ⁻¹' W
  have hc : N ⊆ cantorSet := inter_subset_left
  have sub := hc.trans cantorSet_subset_unitInterval
  have him : g '' N = W := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact hx.2
    · intro hy
      obtain ⟨x,hx,rfl⟩ := hW hy
      exact ⟨x,⟨hx,hy⟩,rfl⟩
  have hzero := measure_mono_null hc nullCantor
  refine ⟨N,hc,hzero,volume.toOuterMeasure.isCaratheodory_of_measure_eq_zero hzero,?_,?_⟩
  · intro hm
    apply hn
    rw [← him]
    exact le_toOuterMeasure_caratheodory volume _
      (hm.image_of_continuousOn_injOn (continuous_g.mono sub) (strict_g.injOn.mono sub))
  · rwa [him]

theorem not_borel : ∃ N ⊆ cantorSet, volume.toOuterMeasure.IsCaratheodory N ∧
    ¬ MeasurableSet[borel ℝ] N := by
  obtain ⟨N,hN,_,h,hb,_⟩ := pullback
  exact ⟨N,hN,h,hb⟩

end
end Arche.Lessons.Astra.AnaLengthAnalysis1.NotBorel
