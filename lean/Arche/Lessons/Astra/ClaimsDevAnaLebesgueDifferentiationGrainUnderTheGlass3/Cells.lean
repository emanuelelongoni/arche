import Mathlib

/-! Generalize the cell construction and descendant count in AnaLengthAnalysis1.Dust
to geometric gaps with two different ratios. -/
namespace Arche.Lessons.Astra.ClaimsDevAnaLebesgueDifferentiationGrainUnderTheGlass3
open MeasureTheory Set Filter Topology
noncomputable section

structure Params where
  a : ℝ
  L : ℝ
  D : ℝ
  ap : 0 < a
  lt : 2*a < 1
  lp : 0 < L
  dp : 0 < D
  sum : L+D = 1
  rule : D = 2*D*a + a

namespace Params
variable (p : Params)

/-- Width of one remaining interval and length removed at step n. -/
def w (n : ℕ) : ℝ := p.L * (1/2 : ℝ)^n + p.D * p.a^n
def gap (n : ℕ) : ℝ := p.a^n

lemma wp (n : ℕ) : 0 < p.w n := by unfold w; have := p.lp; have := p.dp; have := p.ap; positivity
lemma gp (n : ℕ) : 0 < p.gap n := by unfold gap; exact pow_pos p.ap _
lemma shrink (n : ℕ) : p.w n = 2 * p.w (n+1) + p.gap (n+1) := by
  unfold w gap
  rw [pow_succ, pow_succ]
  linear_combination p.a^n * p.rule

/-- After removing the open middle, the next right interval starts at this offset. -/
def offset (n : ℕ) := p.w (n+1) + p.gap (n+1)

def starts : ℕ → Finset ℝ
  | 0 => {0}
  | n+1 => starts n ∪ (starts n).image (fun x => x + p.offset n)

def cell (n : ℕ) (x : ℝ) := Icc x (x + p.w n)
def stage (n : ℕ) := ⋃ x ∈ p.starts n, p.cell n x
def F := ⋂ n, p.stage n

lemma split_cell (n : ℕ) (x : ℝ) :
    p.cell (n+1) x ∪ p.cell (n+1) (x + p.offset n) =
      p.cell n x \ Ioo (x + p.w (n+1)) (x + p.w (n+1) + p.gap (n+1)) := by
  ext y
  simp only [cell, offset, mem_union, Set.mem_sdiff, mem_Icc, mem_Ioo]
  have := p.gp (n+1)
  have := p.wp (n+1)
  rw [p.shrink n]
  grind

lemma next_stage (n : ℕ) :
    p.stage (n+1) =
      ⋃ x ∈ p.starts n, p.cell n x \ Ioo (x + p.w (n+1)) (x + p.w (n+1) + p.gap (n+1)) := by
  simp_rw [← p.split_cell]
  ext y
  simp only [stage, starts, mem_iUnion, Finset.mem_union, Finset.mem_image, mem_union]
  grind

lemma decreasing : Antitone p.stage := by
  apply antitone_nat_of_succ_le
  intro n
  rw [p.next_stage]
  exact iUnion₂_mono fun x _ => sdiff_subset

lemma first : p.stage 0 = Icc 0 1 := by rw [stage, starts]; norm_num [cell, w, p.sum]
lemma sub (n : ℕ) : p.stage n ⊆ Icc 0 1 := p.first ▸ p.decreasing (Nat.zero_le n)

lemma sep (n : ℕ) (x y : ℝ) (hx : x ∈ p.starts n) (hy : y ∈ p.starts n)
    (lt : x < y) : x + p.w n + p.gap n ≤ y := by
  induction n generalizing x y with
  | zero => simp [starts] at hx hy; linarith
  | succ n ih =>
    have rel := p.shrink n
    have gg : p.gap (n+1) ≤ p.gap n := by
      unfold gap
      rw [pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg p.ap.le _) (by linarith [p.lt])
    have pos := p.wp (n+1)
    have g := p.gp (n+1)
    simp only [starts, Finset.mem_union, Finset.mem_image, offset] at hx hy
    rcases hx with hx | ⟨u,hu,rfl⟩ <;> rcases hy with hy | ⟨v,hv,rfl⟩
    · linarith [ih x y hx hy lt]
    · rcases le_or_gt x v with h | h
      · linarith
      · linarith [ih v x hv hx h]
    · linarith [ih u y hu hy (by linarith)]
    · linarith [ih u v hu hv (by linarith)]

theorem count (n : ℕ) : (p.starts n).card = 2^n := by
  induction n with
  | zero => simp [starts]
  | succ n ih =>
    have dis : Disjoint (p.starts n) ((p.starts n).image fun x => x + p.offset n) := by
      rw [Finset.disjoint_left]
      intro y hy H
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp H
      have h := p.sep n x _ hx hy (by unfold offset; linarith [p.wp (n+1),p.gp (n+1)])
      unfold offset at h
      linarith [p.gp n, p.wp (n+1), p.shrink n]
    rw [starts, Finset.card_union_of_disjoint dis,
      Finset.card_image_of_injective _ (fun x y h => add_right_cancel h), ih, pow_succ]
    ring

lemma cells_disjoint (n : ℕ) : PairwiseDisjoint (↑(p.starts n) : Set ℝ) (p.cell n) := by
  intro x hx y hy ne
  refine Set.disjoint_left.mpr ?_
  intro z hz hz'
  rcases ne.lt_or_gt with h|h
  · linarith [p.sep n x y hx hy h, p.gp n, hz.2, hz'.1]
  · linarith [p.sep n y x hy hx h, p.gp n, hz'.2, hz.1]

lemma measurable_stage (n : ℕ) : MeasurableSet (p.stage n) :=
  (p.starts n).measurableSet_biUnion (fun _ _ => measurableSet_Icc)

lemma closed : IsClosed p.F := by
  apply isClosed_iInter
  intro n
  exact (p.starts n).finite_toSet.isClosed_biUnion (fun _ _ => isClosed_Icc)

lemma sub_F : p.F ⊆ Icc 0 1 := (iInter_subset p.stage 0).trans (p.sub 0)

lemma width (n : ℕ) (x : ℝ) : volume.real (p.cell n x) = p.w n := by
  rw [cell, Real.volume_real_Icc_of_le (by linarith [p.wp n])]
  ring

lemma children {n : ℕ} {x : ℝ} (hx : x ∈ p.starts n) :
    p.stage (n+1) ∩ p.cell n x = p.cell (n+1) x ∪ p.cell (n+1) (x + p.offset n) := by
  rw [p.next_stage, p.split_cell]
  ext t
  constructor
  · rintro ⟨ht,hc⟩
    obtain ⟨y,hy,hy'⟩ := mem_iUnion₂.mp ht
    have e : y = x := by
      by_contra ne
      exact Set.disjoint_left.mp (p.cells_disjoint n hy hx ne) hy'.1 hc
    exact e ▸ hy'
  · intro ht
    exact ⟨mem_iUnion₂.mpr ⟨x,hx,ht⟩,ht.1⟩

/-- After m further cuts within one cell, precisely 2^m cells remain. -/
theorem descendants {n : ℕ} {x : ℝ} (hx : x ∈ p.starts n) (m : ℕ) :
    ∃ S : Finset ℝ, S ⊆ p.starts (n+m) ∧ S.card = 2^m ∧
      p.stage (n+m) ∩ p.cell n x = ⋃ y ∈ S, p.cell (n+m) y := by
  induction m generalizing n x with
  | zero =>
    have inc : p.cell n x ⊆ p.stage n := subset_iUnion₂ (s := fun y (_ : y ∈ p.starts n) => p.cell n y) x hx
    refine ⟨{x}, Finset.singleton_subset_iff.mpr hx, by simp, ?_⟩
    simp [inter_eq_self_of_subset_right inc]
  | succ m ih =>
    have ml : x ∈ p.starts (n+1) := by rw [starts]; exact Finset.mem_union_left _ hx
    have mr : x + p.offset n ∈ p.starts (n+1) := by
      rw [starts]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)
    obtain ⟨A,hA,cA,eA⟩ := ih ml
    obtain ⟨B,hB,cB,eB⟩ := ih mr
    have dis : Disjoint (p.cell (n+1) x) (p.cell (n+1) (x + p.offset n)) :=
      p.cells_disjoint _ ml mr (by unfold offset; linarith [p.wp (n+1),p.gp (n+1)])
    have dis' : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro t ht hu
      have inside : t ∈ p.cell (n+1+m) t := left_mem_Icc.mpr (by linarith [p.wp (n+1+m)])
      have a : t ∈ p.stage (n+1+m) ∩ p.cell (n+1) x := by
        rw [eA]; exact mem_iUnion₂.mpr ⟨t,ht,inside⟩
      have b : t ∈ p.stage (n+1+m) ∩ p.cell (n+1) (x + p.offset n) := by
        rw [eB]; exact mem_iUnion₂.mpr ⟨t,hu,inside⟩
      exact Set.disjoint_left.mp dis a.2 b.2
    rw [show n + m.succ = n+1+m by omega]
    refine ⟨A ∪ B,Finset.union_subset hA hB, ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint dis',cA,cB,pow_succ]; ring
    · have sub' : p.stage (n+1+m) ⊆ p.stage (n+1) := p.decreasing (by omega)
      calc
        _ = p.stage (n+1+m) ∩ (p.stage (n+1) ∩ p.cell n x) := by
          rw [← inter_assoc, inter_eq_self_of_subset_left sub']
        _ = _ := by
          rw [p.children hx, inter_union_distrib_left, eA, eB]
          ext z
          simp only [mem_union,mem_iUnion,Finset.mem_union]
          grind

lemma later {n : ℕ} {x : ℝ} (hx : x ∈ p.starts n) (m : ℕ) :
    volume.real (p.stage (n+m) ∩ p.cell n x) =
      p.L * (1/2 : ℝ)^n + p.D * p.a^n * (2*p.a)^m := by
  obtain ⟨S,hS,cS,eS⟩ := p.descendants hx m
  rw [eS,measureReal_biUnion_finset
    (show PairwiseDisjoint (↑S : Set ℝ) (p.cell (n+m)) from
      fun _ hu _ hv ne => p.cells_disjoint _ (hS hu) (hS hv) ne)
    (fun _ _ => measurableSet_Icc) (fun _ _ => measure_Icc_lt_top.ne)]
  simp only [p.width, Finset.sum_const, nsmul_eq_mul, cS, Nat.cast_pow, Nat.cast_ofNat, w, pow_add]
  have h (r : ℝ) : (2:ℝ)^m * r^m = (2*r)^m := (mul_pow _ _ _).symm
  have a := h (1/2)
  have b := h p.a
  norm_num at a
  linear_combination (p.L * (1/2 : ℝ)^n) * a + (p.D * p.a^n) * b

theorem inside {n : ℕ} {x : ℝ} (hx : x ∈ p.starts n) :
    volume.real (p.F ∩ p.cell n x) = p.L * (1/2 : ℝ)^n := by
  let E (m : ℕ) := p.stage (n+m) ∩ p.cell n x
  have de : Antitone E := fun _ _ h => inter_subset_inter (p.decreasing (Nat.add_le_add_left h n)) (Set.Subset.refl _)
  have eq : (⋂ m, E m) = p.F ∩ p.cell n x := by
    ext z
    constructor
    · intro h
      refine ⟨mem_iInter.mpr fun k => ?_, (mem_iInter.mp h 0).2⟩
      exact p.decreasing (show k ≤ n+k by omega) (mem_iInter.mp h k).1
    · rintro ⟨h,hz⟩
      exact mem_iInter.mpr fun k => ⟨mem_iInter.mp h (n+k),hz⟩
  have ht := tendsto_measure_iInter_atTop (s := E) (μ := volume)
    (fun m => ((p.measurable_stage (n+m)).inter measurableSet_Icc).nullMeasurableSet)
    de ⟨0, (measure_mono inter_subset_right).trans_lt measure_Icc_lt_top |>.ne⟩
  rw [eq] at ht
  have fin : volume (p.F ∩ p.cell n x) ≠ ⊤ :=
    (measure_mono inter_subset_right).trans_lt measure_Icc_lt_top |>.ne
  have h : Tendsto (fun m => volume.real (p.stage (n+m) ∩ p.cell n x)) atTop
      (𝓝 (volume.real (p.F ∩ p.cell n x))) := (ENNReal.tendsto_toReal fin).comp ht
  simp_rw [p.later hx] at h
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ 2*p.a by linarith [p.ap]) p.lt
  apply tendsto_nhds_unique h
  simpa only [mul_zero,add_zero] using
    ((tendsto_const_nhds (x := p.L * (1/2 : ℝ)^n)).add (lim.const_mul (p.D*p.a^n)))

end Params
end
end Arche.Lessons.Astra.ClaimsDevAnaLebesgueDifferentiationGrainUnderTheGlass3
