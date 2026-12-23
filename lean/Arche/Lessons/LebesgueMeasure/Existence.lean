import Mathlib

open MeasureTheory Set Function
open scoped ENNReal
namespace Arche.Lessons.LebesgueMeasure.Existence

open Filter Metric
open scoped Topology
noncomputable section
variable {n : ℕ}
local notation "V" => Fin n → ℝ
def Box (s : Set V) := s = ∅ ∨ ∃ I : Fin n → Set ℝ, s = univ.pi I ∧
  ∀ i, (I i).OrdConnected ∧ BddBelow (I i) ∧ BddAbove (I i)

open Classical in
def cost (s : Set V) : ℝ≥0∞ := if Box s then volume s else ∞

lemma price {s : Set V} (h : Box s) : cost s = volume s := by simp [cost,h]
lemma zero : cost (∅ : Set V) = 0 := by rw [price (.inl rfl),measure_empty]
def outer : OuterMeasure (V) := OuterMeasure.ofFunction cost zero

lemma covers (s : Set V) : outer s =
    ⨅ (t : ℕ → Set V) (_ : ∀ i, Box (t i)) (_ : s ⊆ ⋃ i, t i), ∑' i, volume (t i) := by
  rw [outer,OuterMeasure.ofFunction_eq_iInf_mem cost zero
    (P := Box) (fun t ht => by simp [cost,ht])]
  apply iInf_congr
  intro t
  apply iInf_congr
  intro ht
  simp_rw [fun i => price (ht i)]

def rect (a b : V) := univ.pi fun i => Ioo (a i) (b i)

private lemma approx {s : Set V} (h : Box s) {ε : ℝ≥0∞} (he : 0 < ε) :
    ∃ (K B : Set V) (a b : V), (B = ∅ ∨ B = rect a b) ∧ IsCompact K ∧ K ⊆ s ∧ volume s ≤ volume K + ε ∧
      s ⊆ B ∧ volume B ≤ volume s + ε := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · exact ⟨∅,∅,0,0,Or.inl rfl,isCompact_empty,Subset.rfl,by simp,empty_subset _,by simp⟩
  obtain ⟨I,rfl,hI⟩ := h.resolve_left hs.ne_empty
  let l := fun i => sInf (I i)
  let u := fun i => sSup (I i)
  have inner : rect l u ⊆ univ.pi I := by
    intro x hx i _
    have ne : (I i).Nonempty := ⟨hs.choose i,hs.choose_spec i trivial⟩
    obtain ⟨y,hy,ly⟩ := exists_lt_of_csInf_lt ne (hx i trivial).1
    obtain ⟨z,hz,uz⟩ := exists_lt_of_lt_csSup ne (hx i trivial).2
    exact (hI i).1.out hy hz ⟨ly.le,uz.le⟩
  have out : univ.pi I ⊆ Icc l u := fun x hx =>
    ⟨fun i => csInf_le (hI i).2.1 (hx i trivial),fun i => le_csSup (hI i).2.2 (hx i trivial)⟩
  let v (r : ℝ) := ∏ i, ENNReal.ofReal ((u i + r) - (l i - r))
  have eq : volume (univ.pi I) = v 0 := by
    apply le_antisymm
    · simpa [Real.volume_Icc_pi,v] using measure_mono (μ := volume) out
    · simpa [rect,Real.volume_pi_Ioo,v] using measure_mono (μ := volume) inner
  have cont : Continuous v := by
    unfold v
    have c := ENNReal.continuous_coe.comp (continuous_finsetProd Finset.univ
      (f := fun i r => Real.toNNReal ((u i + r) - (l i - r))) (by intros; fun_prop))
    simpa [Function.comp_def,ENNReal.ofNNReal_finsetProd,ENNReal.ofReal] using c
  have fin : v 0 ≠ ∞ := ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top
  have ev : ∀ᶠ r : ℝ in 𝓝[>] 0, v 0 < v (-r) + ε ∧ v r < v 0 + ε := by
    have big := ENNReal.lt_add_right fin he.ne'
    have h₁ : Continuous (fun r => v (-r) + ε) := by fun_prop
    exact ((h₁.continuousWithinAt.eventually (lt_mem_nhds (by simpa using big))).and
      (cont.continuousWithinAt.eventually (gt_mem_nhds big)))
  obtain ⟨r,⟨low,high⟩,hr⟩ := (ev.and self_mem_nhdsWithin).exists
  change 0 < r at hr
  refine ⟨Icc (fun i => l i - -r) (fun i => u i + -r),_,fun i => l i - r,fun i => u i + r,Or.inr rfl,
    isCompact_Icc,?_,?_,?_,?_⟩
  · intro x hx
    apply inner
    intro i _
    have a := hx.1 i
    have b := hx.2 i
    exact ⟨by linarith,by linarith⟩
  · rw [eq,Real.volume_Icc_pi]; exact low.le
  · intro x hx i _
    exact ⟨(sub_lt_self _ hr).trans_le ((out hx).1 i),((out hx).2 i).trans_lt (lt_add_of_pos_right _ hr)⟩
  · rw [eq,rect,Real.volume_pi_Ioo]; exact high.le

-- Split along all side hyperplanes. At a leaf membership in each covering
-- box is constant, so one covering box accounts for the whole cell.
private lemma grid (t : Finset ℕ) (B : ℕ → Set V) (H : Finset (Set V))
    (meas : ∀ P ∈ H, MeasurableSet P) (K : Set V) (cov : K ⊆ ⋃ i ∈ t, B i)
    (same : ∀ x ∈ K, ∀ y ∈ K, (∀ P ∈ H, x ∈ P ↔ y ∈ P) → ∀ i ∈ t, x ∈ B i → y ∈ B i) :
    volume K ≤ ∑ i ∈ t, volume (B i ∩ K) := by
  classical
  induction H using Finset.induction_on generalizing K with
  | empty =>
    rcases K.eq_empty_or_nonempty with rfl|⟨x,hx⟩
    · simp
    obtain ⟨i,hi,hb⟩ := mem_iUnion₂.mp (cov hx)
    have sub : K ⊆ B i ∩ K := fun y hy => ⟨same x hx y hy (by simp) i hi hb,hy⟩
    exact (measure_mono sub).trans (Finset.single_le_sum (f := fun j => volume (B j ∩ K))
      (fun _ _ => bot_le) hi)
  | @insert P H _ ih =>
    have mp := meas P (by simp)
    specialize ih (fun Q hQ => meas Q (by simp [hQ]))
    have a := ih (K ∩ P) (inter_subset_left.trans cov) (by
      intro x hx y hy h; apply same x hx.1 y hy.1; simp; grind)
    have b := ih (K \ P) (sdiff_subset.trans cov) (by
      intro x hx y hy h; apply same x hx.1 y hy.1; simp; grind)
    rw [← measure_inter_add_sdiff K mp]
    refine (add_le_add a b).trans_eq ?_
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [← inter_assoc,← inter_sdiff_assoc,measure_inter_add_sdiff _ mp]
private lemma finiteCover (K : Set V) (hk : IsCompact K) (B : ℕ → Set V)
    (a b : ℕ → V) (form : ∀ i, B i = ∅ ∨ B i = rect (a i) (b i))
    (h : K ⊆ ⋃ i, B i) : volume K ≤ ∑' i, volume (B i) := by
  classical
  have op (i) : IsOpen (B i) := by
    rcases form i with e|e
    · rw [e]; exact isOpen_empty
    rw [e]; exact isOpen_set_pi finite_univ (fun _ _ => isOpen_Ioo)
  obtain ⟨t,cov⟩ := hk.elim_finite_subcover B op h
  let L (p : ℕ × Fin n) := {x : V | a p.1 p.2 < x p.2}
  let R (p : ℕ × Fin n) := {x : V | x p.2 < b p.1 p.2}
  let J := t ×ˢ (Finset.univ : Finset (Fin n))
  let H := J.image L ∪ J.image R
  have meas : ∀ P ∈ H, MeasurableSet P := by
    intro P hp
    rcases Finset.mem_union.mp hp with h|h <;>
      obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp h
    · exact measurableSet_lt measurable_const (measurable_pi_apply _)
    · exact measurableSet_lt (measurable_pi_apply _) measurable_const
  refine (grid t B H meas K cov ?_).trans ((Finset.sum_le_sum
    (fun i _ => measure_mono inter_subset_left)).trans (sum_le_tsum t))
  intro x _ y _ same i hi hx
  rcases form i with e|e
  · simp [e] at hx
  rw [e] at hx ⊢
  intro j _
  have mem : (i,j) ∈ J := by simp [J,hi]
  exact ⟨(same _ (Finset.mem_union_left _ (Finset.mem_image_of_mem L mem))).mp (hx j trivial).1,
    (same _ (Finset.mem_union_right _ (Finset.mem_image_of_mem R mem))).mp (hx j trivial).2⟩

private lemma exactBox {s : Set V} (hs : Box s) : outer s = volume s := by
  refine le_antisymm ((OuterMeasure.ofFunction_le s).trans_eq (price hs)) ?_
  rw [covers]
  refine le_iInf fun t => le_iInf fun ht => le_iInf fun cov => ?_
  refine ENNReal.le_of_forall_pos_le_add fun ε hp _ => ?_
  obtain ⟨δ,pos,sum⟩ := ENNReal.exists_pos_sum_of_countable (ENNReal.coe_pos.mpr hp).ne' ℕ
  obtain ⟨K,_,_,_,_,hk,sub,low,_⟩ := approx hs (ENNReal.coe_pos.mpr (pos 0))
  choose _K B a b form _hk _sub _low inc high using fun i =>
    approx (ht i) (ENNReal.coe_pos.mpr (pos (i+1)))
  have cover : K ⊆ ⋃ i, B i := sub.trans (cov.trans (iUnion_mono inc))
  have bound := (finiteCover K hk B a b form cover).trans (tsum_le_tsum high)
  rw [tsum_add] at bound
  refine low.trans ((add_le_add bound le_rfl).trans ?_)
  rw [add_assoc,add_comm (∑' i, (δ (i+1) : ℝ≥0∞)),← tsum_eq_zero_add' (f := fun i => (δ i : ℝ≥0∞)) CompleteLattice.summable]
  exact add_le_add le_rfl sum.le
private lemma sectionBox {s : Set V} (hs : Box s) (i : Fin n) {J : Set ℝ}
    (hj : J.OrdConnected) : Box (s ∩ {x | x i ∈ J}) := by
  rcases hs with rfl|⟨I,rfl,hI⟩
  · exact Or.inl (by simp)
  refine Or.inr ⟨fun k => I k ∩ (if k = i then J else univ),?_,?_⟩
  · ext x
    simp [Set.mem_pi]
    grind
  · intro k
    exact ⟨(hI k).1.inter (by split; exact hj; infer_instance),
      (hI k).2.1.mono inter_subset_left,(hI k).2.2.mono inter_subset_left⟩

private lemma borelCuts : (inferInstance : MeasurableSpace (V)) ≤
    (outer (n := n)).caratheodory := by
  suffices h : @Measurable (V) (V) outer.caratheodory _ id from fun _ hs => h hs
  refine @Measurable.of_eval (V) (Fin n) (fun _ => ℝ) outer.caratheodory _ id ?_
  intro i
  refine @measurable_of_Iio ℝ (V) _ _ _ outer.caratheodory _ _ _ _ ?_
  intro r
  apply OuterMeasure.ofFunction_caratheodory
  intro s
  by_cases hs : Box s
  · change cost (s ∩ {x | x i < r}) + cost (s \ {x | x i < r}) ≤ cost s
    have right : Box (s \ {x | x i < r}) := by
      simpa [sdiff_eq,compl_ofPred] using sectionBox hs i (ordConnected_Ici (a := r))
    have left : Box (s ∩ {x | x i < r}) := sectionBox hs i (ordConnected_Iio (a := r))
    rw [price left,price right,price hs,
      measure_inter_add_sdiff _ (measurableSet_lt (measurable_pi_apply i) measurable_const)]
  · simp [cost,hs]

private lemma shiftBox {s : Set V} (hs : Box s) (v : V) :
    Box ((v + ·) ⁻¹' s) := by
  rcases hs with rfl|⟨I,rfl,hI⟩
  · exact Or.inl rfl
  refine Or.inr ⟨fun i => (v i + ·) ⁻¹' I i, rfl, fun i => ?_⟩
  obtain ⟨ho,⟨l,hl⟩,⟨u,hu⟩⟩ := hI i
  refine ⟨⟨fun x hx y hy z hz => ho.out hx hy
    ⟨add_le_add_right hz.1 _,add_le_add_right hz.2 _⟩⟩,
    ⟨l-v i,fun x hx => ?_⟩,⟨u-v i,fun x hx => ?_⟩⟩
  · linarith [show l ≤ v i + x from hl hx]
  · linarith [show v i + x ≤ u from hu hx]

-- Only the one-dimensional lengths need translation invariance.
private lemma shiftPrice {s : Set V} (hs : Box s) (v : V) :
    volume ((v + ·) ⁻¹' s) = volume s := by
  rcases hs with rfl|⟨I,rfl,_⟩
  · simp
  change volume (univ.pi fun i => (v i + ·) ⁻¹' I i) = _
  rw [volume_pi,Measure.pi_pi,Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ => measure_preimage_add volume _ _

private lemma translation (v : V) (s : Set V) : outer ((v + ·) ⁻¹' s) = outer s := by
  have le (w : V) (A : Set V) : outer ((w + ·) ⁻¹' A) ≤ outer A := by
    rw [covers A]
    refine le_iInf fun t => le_iInf fun ht => le_iInf fun cov => ?_
    have incl := preimage_mono (f := (w + ·)) cov
    rw [preimage_iUnion] at incl
    refine (measure_mono incl).trans ((measure_iUnion_le _).trans (tsum_le_tsum fun i => ?_))
    rw [exactBox (shiftBox (ht i) w),shiftPrice (ht i) w]
  exact le_antisymm (le v s) (by simpa [preimage_preimage] using le (-v) ((v + ·) ⁻¹' s))

private lemma hullFinite (A : Set V) (ha : outer.IsCaratheodory A) (fin : outer A ≠ ∞) :
    ∃ B, MeasurableSet B ∧ A ⊆ B ∧ outer (B \ A) = 0 := by
  let ε (m : ℕ) := ENNReal.ofReal (1 / ((m:ℝ)+1))
  have near (m : ℕ) : ∃ t : ℕ → Set V, (∀ i, Box (t i)) ∧ A ⊆ ⋃ i, t i ∧
      (∑' i, volume (t i)) < outer A + ε m := by
    have h := ENNReal.lt_add_right fin (show ε m ≠ 0 by unfold ε; positivity)
    conv_lhs at h => rw [covers]
    simpa only [iInf_lt_iff,exists_prop] using h
  choose t ht sub bound using near
  let B := ⋂ m, ⋃ i, t m i
  have borel : MeasurableSet B := by
    apply MeasurableSet.iInter
    intro m
    apply MeasurableSet.iUnion
    intro i
    rcases ht m i with h|⟨I,h,hI⟩
    · rw [h]; exact MeasurableSet.empty
    rw [h]
    exact MeasurableSet.univ_pi fun j => (hI j).1.measurableSet
  have incl : A ⊆ B := subset_iInter sub
  have upper (m) : outer B ≤ outer A + ε m := by
    refine (measure_mono (iInter_subset (fun m => ⋃ i, t m i) m)).trans ?_
    refine (measure_iUnion_le _).trans (le_trans ?_ (bound m).le)
    exact tsum_le_tsum fun i => (exactBox (ht m i)).le
  have small : Tendsto ε atTop (𝓝 0) := by
    simpa [ε] using ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have le : outer B ≤ outer A := by
    simpa using le_of_tendsto_of_tendsto tendsto_const_nhds
      ((tendsto_const_nhds (x := outer A)).add small) (Eventually.of_forall upper)
  refine ⟨B,borel,incl,?_⟩
  rw [ha B,inter_eq_self_of_subset_right incl] at le
  exact nonpos_iff_eq_zero.mp ((ENNReal.add_le_add_iff_left fin).mp (by simpa using le))

private lemma hull (A : Set V) (ha : outer.IsCaratheodory A) :
    ∃ B, MeasurableSet B ∧ A ⊆ B ∧ outer (B \ A) = 0 := by
  have fin (k : ℕ) : outer (A ∩ closedBall 0 (k:ℝ)) ≠ ∞ := by
    have box : Box (closedBall (0 : V) k) := by
      rw [closedBall_pi _ (by positivity)]
      exact Or.inr ⟨_,rfl,fun i => by rw [Real.closedBall_eq_Icc]; exact
        ⟨ordConnected_Icc,bddBelow_Icc,bddAbove_Icc⟩⟩
    exact (lt_of_le_of_lt (measure_mono inter_subset_right)
      ((exactBox box).trans_lt (isCompact_closedBall _ _).measure_lt_top)).ne
  choose B mb inc null using fun k => hullFinite _ (outer.isCaratheodory_inter ha
    (borelCuts _ measurableSet_closedBall)) (fin k)
  refine ⟨⋃ k, B k,MeasurableSet.iUnion mb,?_,?_⟩
  · conv_lhs => rw [← iUnion_inter_closedBall_nat A 0]
    exact iUnion_mono inc
  rw [iUnion_sdiff]
  exact measure_iUnion_null fun k => measure_mono_null (sdiff_subset_sdiff_right
    inter_subset_left) (null k)

/-- ana.lebesgue.existence.proof. Box-cover outer measure, its restriction
to Borel sets, translation invariance and Borel hulls of measurable sets. -/
theorem existence :
    (∀ s : Set V, outer s =
      ⨅ (t : ℕ → Set V) (_ : ∀ i, Box (t i)) (_ : s ⊆ ⋃ i, t i), ∑' i, volume (t i)) ∧
    (∀ I : Fin n → Set ℝ, (∀ i, (I i).OrdConnected ∧ BddBelow (I i) ∧ BddAbove (I i)) →
      outer (univ.pi I) = ∏ i, volume (I i)) ∧
    (∀ s : Set V, MeasurableSet s → outer.IsCaratheodory s) ∧
    (∃ μ : Measure (V), (∀ s, MeasurableSet s → μ s = outer s) ∧
      ∀ v s, μ ((v + ·) ⁻¹' s) = μ s) ∧
    (∀ A : Set V, outer.IsCaratheodory A → ∃ B, MeasurableSet B ∧ A ⊆ B ∧ outer (B \ A) = 0) := by
  refine ⟨covers,?_,fun _ hs => borelCuts _ hs,?_,hull⟩
  · intro I h
    rw [exactBox (Or.inr ⟨I,rfl,h⟩),volume_pi,Measure.pi_pi]
  · let μ : Measure (V) := outer.toMeasure borelCuts
    have val : ∀ s, MeasurableSet s → μ s = outer s := fun _ h => toMeasure_apply _ _ h
    refine ⟨μ,val,?_⟩
    have inv : μ.IsAddLeftInvariant := by
      constructor
      intro v
      ext s hs
      rw [Measure.map_apply (by fun_prop) hs,val _ (hs.preimage (by fun_prop)),val _ hs,translation]
    exact measure_preimage_add μ

end
end Arche.Lessons.LebesgueMeasure.Existence
