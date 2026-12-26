import Arche.Lessons.RiemannIntegral.Defs

/-! The Smith–Volterra–Cantor dust and the lower and upper sums of its indicator. -/
namespace Arche.Lessons.Astra.AnaLengthAnalysis1.Dust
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

lemma closed : IsClosed F := by
  apply isClosed_iInter
  intro n
  exact (starts n).finite_toSet.isClosed_biUnion (fun _ _ => isClosed_Icc)

lemma sub_F : F ⊆ Icc 0 1 := (iInter_subset stage 0).trans (sub 0)

lemma width (n : ℕ) (x : ℝ) : volume.real (cell n x) = w n := by
  rw [cell, Real.volume_real_Icc_of_le (by linarith [wp n])]
  ring

lemma children {n : ℕ} {x : ℝ} (hx : x ∈ starts n) :
    stage (n+1) ∩ cell n x = cell (n+1) x ∪ cell (n+1) (x + offset n) := by
  rw [next_stage, split_cell]
  ext t
  constructor
  · rintro ⟨ht,hc⟩
    obtain ⟨y,hy,hy'⟩ := mem_iUnion₂.mp ht
    have e : y = x := by
      by_contra ne
      exact Set.disjoint_left.mp (cells_disjoint n hy hx ne) hy'.1 hc
    exact e ▸ hy'
  · intro ht
    exact ⟨mem_iUnion₂.mpr ⟨x,hx,ht⟩,ht.1⟩

/-- After m further cuts within one cell, precisely 2^m cells remain. -/
theorem descendants {n : ℕ} {x : ℝ} (hx : x ∈ starts n) (m : ℕ) :
    ∃ S : Finset ℝ, S ⊆ starts (n+m) ∧ S.card = 2^m ∧
      stage (n+m) ∩ cell n x = ⋃ y ∈ S, cell (n+m) y := by
  induction m generalizing n x with
  | zero =>
    have inc : cell n x ⊆ stage n := subset_iUnion₂ (s := fun y (_ : y ∈ starts n) => cell n y) x hx
    refine ⟨{x}, Finset.singleton_subset_iff.mpr hx, by simp, ?_⟩
    simp [inter_eq_self_of_subset_right inc]
  | succ m ih =>
    have ml : x ∈ starts (n+1) := by rw [starts]; exact Finset.mem_union_left _ hx
    have mr : x + offset n ∈ starts (n+1) := by
      rw [starts]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)
    obtain ⟨A,hA,cA,eA⟩ := ih ml
    obtain ⟨B,hB,cB,eB⟩ := ih mr
    have dis : Disjoint (cell (n+1) x) (cell (n+1) (x + offset n)) :=
      cells_disjoint _ ml mr (by unfold offset; linarith [wp (n+1),gp (n+1)])
    have dis' : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro t ht hu
      have inside : t ∈ cell (n+1+m) t := left_mem_Icc.mpr (by linarith [wp (n+1+m)])
      have a : t ∈ stage (n+1+m) ∩ cell (n+1) x := by
        rw [eA]; exact mem_iUnion₂.mpr ⟨t,ht,inside⟩
      have b : t ∈ stage (n+1+m) ∩ cell (n+1) (x + offset n) := by
        rw [eB]; exact mem_iUnion₂.mpr ⟨t,hu,inside⟩
      exact Set.disjoint_left.mp dis a.2 b.2
    rw [show n + m.succ = n+1+m by omega]
    refine ⟨A ∪ B,Finset.union_subset hA hB, ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint dis',cA,cB,pow_succ]; ring
    · have sub' : stage (n+1+m) ⊆ stage (n+1) := decreasing (by omega)
      calc
        _ = stage (n+1+m) ∩ (stage (n+1) ∩ cell n x) := by
          rw [← inter_assoc, inter_eq_self_of_subset_left sub']
        _ = _ := by
          rw [children hx, inter_union_distrib_left, eA, eB]
          ext z
          simp only [mem_union,mem_iUnion,Finset.mem_union]
          grind

lemma later {n : ℕ} {x : ℝ} (hx : x ∈ starts n) (m : ℕ) :
    volume.real (stage (n+m) ∩ cell n x) =
      ((1/2 : ℝ)^n + (1/4 : ℝ)^n * (1/2 : ℝ)^m)/2 := by
  obtain ⟨S,hS,cS,eS⟩ := descendants hx m
  rw [eS,measureReal_biUnion_finset
    (show PairwiseDisjoint (↑S : Set ℝ) (cell (n+m)) from
      fun _ hu _ hv ne => cells_disjoint _ (hS hu) (hS hv) ne)
    (fun _ _ => measurableSet_Icc) (fun _ _ => measure_Icc_lt_top.ne)]
  simp only [width, Finset.sum_const, nsmul_eq_mul, cS, Nat.cast_pow, Nat.cast_ofNat, w, pow_add]
  have h (r : ℝ) : (2:ℝ)^m * r^m = (2*r)^m := (mul_pow _ _ _).symm
  have a := h (1/2)
  have b := h (1/4)
  norm_num only [show (2:ℝ)*(1/2)=1 by norm_num, show (2:ℝ)*(1/4)=1/2 by norm_num, one_pow] at a b
  linear_combination ((1/2 : ℝ)^n/2) * a + ((1/4 : ℝ)^n/2) * b

theorem inside {n : ℕ} {x : ℝ} (hx : x ∈ starts n) :
    volume.real (F ∩ cell n x) = (1/2 : ℝ)^n/2 := by
  let E (m : ℕ) := stage (n+m) ∩ cell n x
  have de : Antitone E := fun _ _ h => inter_subset_inter (decreasing (Nat.add_le_add_left h n)) (Set.Subset.refl _)
  have eq : (⋂ m, E m) = F ∩ cell n x := by
    ext z
    constructor
    · intro h
      refine ⟨mem_iInter.mpr fun k => ?_, (mem_iInter.mp h 0).2⟩
      exact decreasing (show k ≤ n+k by omega) (mem_iInter.mp h k).1
    · rintro ⟨h,hz⟩
      exact mem_iInter.mpr fun k => ⟨mem_iInter.mp h (n+k),hz⟩
  have ht := tendsto_measure_iInter_atTop (s := E) (μ := volume)
    (fun m => ((measurable_stage (n+m)).inter measurableSet_Icc).nullMeasurableSet)
    de ⟨0, (measure_mono inter_subset_right).trans_lt measure_Icc_lt_top |>.ne⟩
  rw [eq] at ht
  have fin : volume (F ∩ cell n x) ≠ ⊤ :=
    (measure_mono inter_subset_right).trans_lt measure_Icc_lt_top |>.ne
  have h : Tendsto (fun m => volume.real (stage (n+m) ∩ cell n x)) atTop
      (𝓝 (volume.real (F ∩ cell n x))) := (ENNReal.tendsto_toReal fin).comp ht
  simp_rw [later hx] at h
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  apply tendsto_nhds_unique h
  simpa only [mul_zero,add_zero] using
    ((tendsto_const_nhds (x := (1/2 : ℝ)^n)).add (lim.const_mul ((1/4:ℝ)^n))).div_const 2

theorem share {n : ℕ} {x : ℝ} (hx : x ∈ starts n) :
    volume.real (F ∩ cell n x) = volume.real (cell n x) / (1 + (1/2 : ℝ)^n) := by
  rw [inside hx,width,w,eq_div_iff (by positivity)]
  have he : (1/4 : ℝ)^n = (1/2 : ℝ)^n*(1/2 : ℝ)^n := by rw [← mul_pow]; norm_num
  rw [he]
  ring

theorem length : volume.real F = 1/2 := by
  have h := inside (n := 0) (x := 0) (by simp [starts])
  have e : cell 0 0 = Icc 0 1 := by norm_num [cell,w]
  rwa [e,inter_eq_self_of_subset_left sub_F,pow_zero] at h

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
    (∀ n : ℕ, (starts n).card = 2^n ∧
      PairwiseDisjoint (↑(starts n) : Set ℝ) (cell n) ∧
      ∀ x ∈ starts n, volume.real (cell n x) = ((1/2 : ℝ)^n + (1/4 : ℝ)^n)/2) ∧
    IsClosed F ∧ (∀ a b : ℝ, a < b → ¬ Icc a b ⊆ F) ∧ volume.real F = 1/2 ∧
    (∀ n : ℕ, ∀ x ∈ starts n,
      volume.real (F ∩ cell n x) = volume.real (cell n x) / (1 + (1/2 : ℝ)^n)) ∧
    (∀ p : Partition 0 1, lower d p = 0 ∧ 1/2 ≤ upper d p) ∧
    ¬ Arche.Lessons.RiemannIntegral.Defs.Integrable d 0 1 := by
  have all (p : Partition 0 1) : lower d p = 0 ∧ 1/2 ≤ upper d p := by
    simpa only [inter_eq_self_of_subset_right sub_F,length] using sums p
  refine ⟨fun n => ⟨count n, cells_disjoint n, fun x _ => width n x⟩, closed, ?_,
    length, fun _ _ hx => share hx, all, ?_⟩
  · intro a b hab h
    obtain ⟨t,ht,hn⟩ := hole hab
    exact hn (h ht)
  · intro hi
    obtain ⟨p,hp⟩ := hi.2 (1/2) (by norm_num)
    linarith [(all p).1, (all p).2]

end
end Arche.Lessons.Astra.AnaLengthAnalysis1.Dust
