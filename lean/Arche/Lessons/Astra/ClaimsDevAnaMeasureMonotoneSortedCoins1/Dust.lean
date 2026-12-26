import Arche.Lessons.RiemannIntegral.Defs

/-! The Smith–Volterra–Cantor dust and the lower and upper sums of its indicator. -/
namespace Arche.Lessons.Astra.ClaimsDevAnaMeasureMonotoneSortedCoins1.Dust
open MeasureTheory Set Filter Topology
open Arche.Lessons.RiemannIntegral.Defs
noncomputable section

/-- Width of one remaining interval and length removed at step n. -/
def w (n : ℕ) : ℝ := ((1/2 : ℝ)^n + (1/4 : ℝ)^n)/2
def gap (n : ℕ) : ℝ := (1/4 : ℝ)^n

lemma wp (n : ℕ) : 0 < w n := by unfold w; positivity
lemma gp (n : ℕ) : 0 < gap n := by unfold gap; positivity
lemma shrink (n : ℕ) : w n = 2 * w (n+1) + gap (n+1) := by
  unfold w gap
  rw [pow_succ, pow_succ]
  ring

/-- After removing the open middle, the next right interval starts at this offset. -/
def offset (n : ℕ) := w (n+1) + gap (n+1)

def starts : ℕ → Finset ℝ
  | 0 => {0}
  | n+1 => starts n ∪ (starts n).image (fun x => x + offset n)

def cell (n : ℕ) (x : ℝ) := Icc x (x + w n)
def stage (n : ℕ) := ⋃ x ∈ starts n, cell n x
def F := ⋂ n, stage n

lemma split_cell (n : ℕ) (x : ℝ) :
    cell (n+1) x ∪ cell (n+1) (x + offset n) =
      cell n x \ Ioo (x + w (n+1)) (x + w (n+1) + gap (n+1)) := by
  ext y
  simp only [cell, offset, mem_union, Set.mem_sdiff, mem_Icc, mem_Ioo]
  have := gp (n+1)
  have := wp (n+1)
  rw [shrink n]
  grind

lemma next_stage (n : ℕ) :
    stage (n+1) =
      ⋃ x ∈ starts n, cell n x \ Ioo (x + w (n+1)) (x + w (n+1) + gap (n+1)) := by
  simp_rw [← split_cell]
  ext y
  simp only [stage, starts, mem_iUnion, Finset.mem_union, Finset.mem_image, mem_union]
  grind

lemma decreasing : Antitone stage := by
  apply antitone_nat_of_succ_le
  intro n
  rw [next_stage]
  exact iUnion₂_mono fun x _ => sdiff_subset

lemma first : stage 0 = Icc 0 1 := by rw [stage, starts]; norm_num [cell, w]
lemma sub (n : ℕ) : stage n ⊆ Icc 0 1 := first ▸ decreasing (Nat.zero_le n)

lemma sep (n : ℕ) (x y : ℝ) (hx : x ∈ starts n) (hy : y ∈ starts n)
    (lt : x < y) : x + w n + gap n ≤ y := by
  induction n generalizing x y with
  | zero => simp [starts] at hx hy; linarith
  | succ n ih =>
    have rel := shrink n
    have gg : gap (n+1) ≤ gap n := by
      unfold gap
      rw [pow_succ]
      linarith [gp n, show 0 < (1/4 : ℝ)^n by positivity]
    have pos := wp (n+1)
    have g := gp (n+1)
    simp only [starts, Finset.mem_union, Finset.mem_image, offset] at hx hy
    rcases hx with hx | ⟨u,hu,rfl⟩ <;> rcases hy with hy | ⟨v,hv,rfl⟩
    · linarith [ih x y hx hy lt]
    · rcases le_or_gt x v with h | h
      · linarith
      · linarith [ih v x hv hx h]
    · linarith [ih u y hu hy (by linarith)]
    · linarith [ih u v hu hv (by linarith)]

theorem count (n : ℕ) : (starts n).card = 2^n := by
  induction n with
  | zero => simp [starts]
  | succ n ih =>
    have dis : Disjoint (starts n) ((starts n).image fun x => x + offset n) := by
      rw [Finset.disjoint_left]
      intro y hy H
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp H
      have h := sep n x _ hx hy (by unfold offset; linarith [wp (n+1),gp (n+1)])
      unfold offset at h
      linarith [gp n, wp (n+1), shrink n]
    rw [starts, Finset.card_union_of_disjoint dis,
      Finset.card_image_of_injective _ (fun x y h => add_right_cancel h), ih, pow_succ]
    ring

lemma cells_disjoint (n : ℕ) : PairwiseDisjoint (↑(starts n) : Set ℝ) (cell n) := by
  intro x hx y hy ne
  refine Set.disjoint_left.mpr ?_
  intro z hz hz'
  rcases ne.lt_or_gt with h|h
  · linarith [sep n x y hx hy h, gp n, hz.2, hz'.1]
  · linarith [sep n y x hy hx h, gp n, hz'.2, hz.1]

lemma measurable_stage (n : ℕ) : MeasurableSet (stage n) :=
  (starts n).measurableSet_biUnion (fun _ _ => measurableSet_Icc)

lemma size (n : ℕ) : volume.real (stage n) = (1 + (1/2 : ℝ)^n)/2 := by
  unfold stage
  rw [measureReal_biUnion_finset (cells_disjoint n) (fun _ _ => measurableSet_Icc)
    (fun _ _ => measure_Icc_lt_top.ne)]
  have he (x : ℝ) : volume.real (cell n x) = w n := by
    rw [cell, Real.volume_real_Icc_of_le (by linarith [wp n])]
    ring
  simp only [he, Finset.sum_const, nsmul_eq_mul, count, Nat.cast_pow, Nat.cast_ofNat, w]
  rw [← mul_div_assoc, mul_add, ← mul_pow, ← mul_pow]
  norm_num

lemma measurable_F : MeasurableSet F := MeasurableSet.iInter measurable_stage

lemma sub_F : F ⊆ Icc 0 1 := (iInter_subset stage 0).trans (sub 0)

theorem length : volume.real F = 1/2 := by
  have ht := tendsto_measure_iInter_atTop (μ := volume)
    (fun n => (measurable_stage n).nullMeasurableSet) decreasing
    ⟨0, by rw [first]; finiteness⟩
  have fin : volume F ≠ ⊤ := (measure_mono sub_F).trans_lt measure_Icc_lt_top |>.ne
  have h : Tendsto (fun n => volume.real (stage n)) atTop (𝓝 (volume.real F)) :=
    (ENNReal.tendsto_toReal fin).comp ht
  simp_rw [size] at h
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  apply tendsto_nhds_unique h
  simpa using ((tendsto_const_nhds (x := (1:ℝ))).add lim).div_const 2

/-- At sufficiently fine scale the cell containing a ends before b.
A point in the gap immediately to its right misses every cell of this stage. -/
theorem hole {a b : ℝ} (ab : a < b) : ∃ t ∈ Icc a b, t ∉ F := by
  have lim : Tendsto w atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    have g := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)
    unfold w
    simpa only [zero_add, zero_div] using (h.add g).div_const 2
  obtain ⟨n,hn⟩ := (lim.eventually (gt_mem_nhds (sub_pos.mpr ab))).exists
  change w n < b-a at hn
  by_cases ha : a ∈ F
  · have hs : a ∈ stage n := mem_iInter.mp ha n
    obtain ⟨x,hx,hax⟩ := mem_iUnion₂.mp hs
    obtain ⟨t,ht,hu⟩ := exists_between (lt_min
      (show x + w n < b by linarith [hax.1]) (lt_add_of_pos_right _ (gp n)))
    obtain ⟨tb,tg⟩ := lt_min_iff.mp hu
    refine ⟨t,⟨hax.2.trans ht.le,tb.le⟩,fun htF => ?_⟩
    obtain ⟨y,hy,hty⟩ := mem_iUnion₂.mp (show t ∈ stage n from mem_iInter.mp htF n)
    rcases le_or_gt y x with h|h
    · linarith [hty.2]
    · linarith [sep n x y hx hy h, hty.1]
  · exact ⟨a,left_mem_Icc.mpr ab.le,ha⟩

def d : ℝ → ℝ := F.indicator 1

lemma bounded (a b : ℝ) : Bounded d a b := by
  refine ⟨1,fun t _ => ?_⟩
  by_cases h : t ∈ F <;> simp [d,h]

lemma cell_sums {a b : ℝ} (ab : a < b) :
    lo d a b = 0 ∧ volume.real (Icc a b ∩ F) ≤ hi d a b * (b-a) := by
  obtain ⟨t,ht,hout⟩ := hole ab
  have bounds := (bounded a b).bounds ht
  rw [show d t = 0 by simp [d,hout]] at bounds
  refine ⟨le_antisymm bounds.1 (le_lo ab.le ?_),?_⟩
  · intro x _
    by_cases h : x ∈ F <;> simp [d,h]
  · rcases (Icc a b ∩ F).eq_empty_or_nonempty with h|⟨x,hx,hF⟩
    · rw [h, measureReal_empty]
      exact mul_nonneg bounds.2 (sub_nonneg.mpr ab.le)
    have hhi := ((bounded a b).bounds hx).2
    rw [show d x = 1 by simp [d,hF]] at hhi
    calc
      _ ≤ volume.real (Icc a b) := measureReal_mono inter_subset_left
      _ = b-a := Real.volume_real_Icc_of_le ab.le
      _ ≤ _ := le_mul_of_one_le_left (sub_nonneg.mpr ab.le) hhi

lemma sums {a b : ℝ} (p : Partition a b) :
    lower d p = 0 ∧ volume.real (Icc a b ∩ F) ≤ upper d p := by
  induction p with
  | one e =>
    obtain ⟨l,u⟩ := cell_sums e
    exact ⟨by simp [Arche.Lessons.RiemannIntegral.Defs.lower, Partition.total,l], u⟩
  | @join x y z p q ih jh =>
    change lower d p + lower d q = 0 ∧ _ ≤ upper d p + upper d q
    refine ⟨by rw [ih.1,jh.1,add_zero],?_⟩
    rw [← Icc_union_Icc_eq_Icc p.lt.le q.lt.le, union_inter_distrib_right]
    exact (measureReal_union_le _ _).trans (add_le_add ih.2 jh.2)

theorem dust :
    (∀ p : Partition 0 1, lower d p = 0 ∧ 1/2 ≤ upper d p) ∧
    (∫ x in Icc (0:ℝ) 1, d x) = 1/2 := by
  constructor
  · intro p
    simpa only [inter_eq_self_of_subset_right sub_F,length] using sums p
  · rw [d, setIntegral_indicator measurable_F, inter_eq_self_of_subset_right sub_F]
    simpa using length

end
end Arche.Lessons.Astra.ClaimsDevAnaMeasureMonotoneSortedCoins1.Dust
