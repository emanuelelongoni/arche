import Mathlib
import Arche.Lessons.LebesgueMeasure.Differentiation

open Set Filter Topology MeasureTheory
namespace Arche.Lessons.LebesgueMeasure.AbsolutelyContinuous

/-- Growth at most `ε` on every finite set of disjoint intervals of total length at most `δ`. -/
def Controls (f : ℝ → ℝ) (a b ε δ : ℝ) : Prop :=
  ∀ (s : Finset ℕ) (x y : ℕ → ℝ),
    (∀ i ∈ s, a ≤ x i ∧ x i < y i ∧ y i ≤ b) →
    (s : Set ℕ).PairwiseDisjoint (fun i => Ioo (x i) (y i)) →
    (∑ i ∈ s, (y i - x i)) ≤ δ → (∑ i ∈ s, |f (y i) - f (x i)|) ≤ ε

/-- Condition (1) of ana.lebesgue.absolutely-continuous. -/
def AbsCont (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ Controls f a b ε δ

/-- Condition (2) of ana.lebesgue.absolutely-continuous. -/
def IsIntegralOf (f g : ℝ → ℝ) (a b : ℝ) : Prop :=
  IntegrableOn g (Icc a b) ∧ ∀ x ∈ Icc a b, f x = f a + ∫ t in a..x, g t

private lemma small {μ : Measure ℝ} {g : ℝ → ℝ} (hg : Integrable g μ)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ S : Set ℝ, μ S ≤ ENNReal.ofReal δ →
      (∫ x in S, ‖g x‖ ∂μ) ≤ ε := by
  have t := hg.norm.tendsto_setIntegral_nhds_zero (s := id)
    (l := comap (fun s : Set ℝ => μ s) (𝓝 0)) tendsto_comap
  obtain ⟨r,hr,h⟩ := (ENNReal.nhds_zero_basis.comap (fun s : Set ℝ => μ s)).mem_iff.mp
    (t (gt_mem_nhds he))
  obtain ⟨δ,_,hd,hd'⟩ := ENNReal.lt_iff_exists_real_btwn.mp hr
  exact ⟨δ,ENNReal.ofReal_pos.mp hd,fun S hS =>
    le_of_lt (show (∫ x in S, ‖g x‖ ∂μ) < ε from h (show μ S < r from hS.trans_lt hd'))⟩

/-- ana.lebesgue.absolutely-continuous.proof, step 1. Bound the total growth by
the integral of the norm over the union of the disjoint open intervals. -/
theorem integralToAC {a b : ℝ} {f g : ℝ → ℝ} (hg : IntegrableOn g (Icc a b))
    (hf : ∀ x ∈ Icc a b, f x = f a + ∫ t in a..x, g t) :
    AbsCont f a b := by
  intro ε he
  obtain ⟨δ,hd,hs⟩ := small hg he
  refine ⟨δ,hd,?_⟩
  intro s x y h dis len
  let J := fun i => Ioo (x i) (y i)
  let B := ⋃ i ∈ s, J i
  have sub (i) (hi : i ∈ s) : J i ⊆ Icc a b :=
    Ioo_subset_Icc_self.trans (Icc_subset_Icc (h i hi).1 (h i hi).2.2)
  have sb : B ⊆ Icc a b := iUnion₂_subset sub
  have inte (z : ℝ) (hz : z ∈ Icc a b) : IntervalIntegrable g volume a z :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hz.1).mpr
      (hg.mono_set (Icc_subset_Icc le_rfl hz.2))
  have growth : (∑ i ∈ s, |f (y i) - f (x i)|) ≤ ∫ t in B, ‖g t‖ := by
    unfold B
    rw [integral_biUnion_finset s (fun _ _ => measurableSet_Ioo) dis
      (fun i hi => (hg.mono_set (sub i hi)).norm)]
    apply Finset.sum_le_sum
    intro i hi
    obtain ⟨ha,hxy,hb⟩ := h i hi
    have hx : x i ∈ Icc a b := ⟨ha,hxy.le.trans hb⟩
    have hy : y i ∈ Icc a b := ⟨ha.trans hxy.le,hb⟩
    rw [hf _ hy,hf _ hx,add_sub_add_left_eq_sub,
      intervalIntegral.integral_interval_sub_left (inte _ hy) (inte _ hx),
      intervalIntegral.integral_of_le hxy.le, ← Real.norm_eq_abs]
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact norm_integral_le_integral_norm _
  have bound : volume.real B ≤ δ := by
    refine (measureReal_biUnion_finset_le s J).trans (le_trans ?_ len)
    apply Finset.sum_le_sum
    intro i hi
    rw [show J i = Ioo _ _ from rfl,Real.volume_real_Ioo,
      max_eq_left (sub_nonneg.mpr (h i hi).2.1.le)]
  have fin : volume B ≠ ⊤ := ne_of_lt ((measure_mono sb).trans_lt isCompact_Icc.measure_lt_top)
  have low : volume B ≤ ENNReal.ofReal δ := by
    simpa [measureReal_def,ENNReal.ofReal_toReal fin] using ENNReal.ofReal_le_ofReal bound
  have smallB := hs B ((Measure.restrict_le_self B).trans low)
  rw [Measure.restrict_restrict_of_subset sb] at smallB
  exact growth.trans smallB

/-- ana.lebesgue.absolutely-continuous.proof, step 2 up to the distribution
identity. The least point attaining a level is extended constantly above f b. -/
theorem growthMeasure {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hm : MonotoneOn f (Icc a b))
    (ac : AbsCont f a b) :
    ∃ s : ℝ → ℝ, Measurable s ∧
      (∀ t ∈ Ioc (f a) (f b), IsLeast {x ∈ Icc a b | t ≤ f x} (s t)) ∧
      let ν := (volume.restrict (Ioc (f a) (f b))).map s
      IsFiniteMeasure ν ∧ ∀ x ∈ Icc a b, ν (Icc a x) = ENNReal.ofReal (f x - f a) := by
  have hc : ContinuousOn f (Icc a b) := by
    intro x hx
    apply Metric.continuousWithinAt_iff.mpr
    intro ε he
    obtain ⟨δ,hd,h⟩ := ac (ε/2) (half_pos he)
    have small (u v : ℝ) (hu : a ≤ u) (hv : v ≤ b) (huv : u < v) (d : v-u ≤ δ) :
        |f v - f u| ≤ ε/2 := by
      simpa using h {0} (fun _ => u) (fun _ => v) (fun _ _ => ⟨hu,huv,hv⟩)
        (by simp) (by simpa using d)
    refine ⟨δ,hd,?_⟩
    intro y hy dy
    rw [Real.dist_eq,abs_lt] at dy
    rw [Real.dist_eq]
    rcases lt_trichotomy x y with hxy|rfl|hyx
    · exact (small x y hx.1 hy.2 hxy dy.2.le).trans_lt (half_lt_self he)
    · simpa using he
    · rw [abs_sub_comm]
      exact (small y x hy.1 hx.2 hyx (by linarith)).trans_lt (half_lt_self he)
  have pick (t : ℝ) : ∃ z, IsLeast {x ∈ Icc a b | min t (f b) ≤ f x} z := by
    have cl := hc.preimage_isClosed_of_isClosed isClosed_Icc
      (isClosed_Ici (a := min t (f b)))
    exact (isCompact_Icc.of_isClosed_subset cl inter_subset_left).exists_isLeast
      ⟨b,right_mem_Icc.mpr hab,min_le_right t (f b)⟩
  choose s hs using pick
  have ms : Monotone s := by
    intro t u h
    exact (hs t).2 ⟨(hs u).1.1,(min_le_min_right _ h).trans (hs u).1.2⟩
  have spec (t) (ht : t ∈ Ioc (f a) (f b)) :
      IsLeast {x ∈ Icc a b | t ≤ f x} (s t) := by
    simpa only [min_eq_left ht.2] using hs t
  refine ⟨s,ms.measurable,spec,?_,?_⟩
  · have : IsFiniteMeasure (volume.restrict (Ioc (f a) (f b))) :=
      ⟨by rw [Measure.restrict_apply_univ,Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    infer_instance
  · intro x hx
    rw [Measure.map_apply ms.measurable measurableSet_Icc,
      Measure.restrict_apply (ms.measurable measurableSet_Icc)]
    have eq : s ⁻¹' Icc a x ∩ Ioc (f a) (f b) = Ioc (f a) (f x) := by
      ext t
      constructor
      · rintro ⟨h,ht⟩
        exact ⟨ht.1,(spec t ht).1.2.trans (hm (spec t ht).1.1 hx h.2)⟩
      · intro h
        have ht : t ∈ Ioc (f a) (f b) :=
          ⟨h.1,h.2.trans (hm hx (right_mem_Icc.mpr hab) hx.2)⟩
        exact ⟨⟨(spec t ht).1.1.1,(spec t ht).2 ⟨hx,h.2⟩⟩,ht⟩
    rw [eq,Real.volume_Ioc]

/-- The intervals may be indexed by any type, and may be empty. -/
private lemma Controls.sum {f : ℝ → ℝ} {a b ε δ : ℝ} (h : Controls f a b ε δ)
    {ι : Type*} (s : Finset ι) (x y : ι → ℝ)
    (hs : ∀ i ∈ s, a ≤ x i ∧ x i ≤ y i ∧ y i ≤ b)
    (hd : (s : Set ι).PairwiseDisjoint fun i => Ioo (x i) (y i))
    (hl : (∑ i ∈ s, (y i - x i)) ≤ δ) : (∑ i ∈ s, |f (y i) - f (x i)|) ≤ ε := by
  classical
  let t := s.filter fun i => x i < y i
  have red (F : ι → ℝ) (hF : ∀ i, x i = y i → F i = 0) : ∑ i ∈ t, F i = ∑ i ∈ s, F i := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hn => hF i ?_
    exact le_antisymm (hs i hi).2.1 (not_lt.mp fun hlt => hn (Finset.mem_filter.mpr ⟨hi,hlt⟩))
  let e := t.equivFin
  let u (z : ι → ℝ) (k : ℕ) : ℝ := if hk : k < t.card then z (e.symm ⟨k,hk⟩) else 0
  have hu (z) (k : Fin t.card) : u z k = z (e.symm k) := by simp [u]
  have tr (F : ι → ℝ) (G : ℕ → ℝ) (hG : ∀ k : Fin t.card, G k = F (e.symm k)) :
      ∑ k ∈ Finset.range t.card, G k = ∑ i ∈ t, F i := by
    rw [Finset.sum_range,← Finset.sum_coe_sort t F,← e.symm.sum_comp]
    exact Finset.sum_congr rfl fun k _ => hG k
  have res := h (Finset.range t.card) (u x) (u y) (by
      intro k hk
      have hk := Finset.mem_range.mp hk
      have hm := Finset.mem_filter.mp (e.symm ⟨k,hk⟩).2
      rw [show u x k = _ from hu x ⟨k,hk⟩,show u y k = _ from hu y ⟨k,hk⟩]
      exact ⟨(hs _ hm.1).1,hm.2,(hs _ hm.1).2.2⟩) (by
      intro k hk l hl hkl
      have hk := Finset.mem_range.mp (Finset.mem_coe.mp hk)
      have hl := Finset.mem_range.mp (Finset.mem_coe.mp hl)
      have hm := (Finset.mem_filter.mp (e.symm ⟨k,hk⟩).2).1
      have hm' := (Finset.mem_filter.mp (e.symm ⟨l,hl⟩).2).1
      have := hd hm hm' (fun he => hkl (by
        simpa using congrArg Fin.val (e.symm.injective (Subtype.ext he))))
      simpa only [Function.onFun,show u x k = _ from hu x ⟨k,hk⟩,show u y k = _ from hu y ⟨k,hk⟩,
        show u x l = _ from hu x ⟨l,hl⟩,show u y l = _ from hu y ⟨l,hl⟩] using this) (by
      rw [tr (fun i => y i - x i) _ (fun k => by rw [hu,hu]),
        red _ (fun i hi => by rw [hi,sub_self])]
      exact hl)
  rwa [tr (fun i => |f (y i) - f (x i)|) _ (fun k => by rw [hu,hu]),
    red _ (fun i hi => by rw [hi,sub_self,abs_zero])] at res

/-- Step 2: a set of measure zero has no growth. Cover it by an open set of measure below `δ`
and add up the growth over the components. -/
private lemma growthAC {a b : ℝ} {f : ℝ → ℝ} (hm : MonotoneOn f (Icc a b))
    (ac : AbsCont f a b) {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hν : ∀ x ∈ Icc a b, ν (Icc a x) = ENNReal.ofReal (f x - f a)) :
    ν.restrict (Icc a b) ≪ volume := by
  intro B hB
  rw [Measure.restrict_apply₀' measurableSet_Icc.nullMeasurableSet]
  refine nonpos_iff_eq_zero.mp (ENNReal.le_of_forall_pos_le_add fun ε he _ => ?_)
  rw [zero_add]
  obtain ⟨δ,hd,hδ⟩ := ac ε (by exact_mod_cast he)
  obtain ⟨O,hBO,ho,hO⟩ := B.exists_isOpen_lt_of_lt (μ := volume) (ENNReal.ofReal δ)
    (by rw [hB]; exact ENNReal.ofReal_pos.mpr hd)
  -- the components of `O` that meet `[a, b]`
  let C := connectedComponentIn O '' (O ∩ Icc a b)
  have dis : C.PairwiseDisjoint id := by
    rintro _ ⟨x,_,rfl⟩ _ ⟨y,_,rfl⟩ hn
    exact disjoint_left.mpr fun _ hx hy =>
      hn ((connectedComponentIn_eq hx).trans (connectedComponentIn_eq hy).symm)
  have cnt : C.Countable := by
    apply dis.countable_of_isOpen
    · rintro _ ⟨x,_,rfl⟩
      exact ho.connectedComponentIn
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨x,mem_connectedComponentIn hx.1⟩
  have : Countable C := cnt
  let c (J : C) := sInf (J.1 ∩ Icc a b)
  let d (J : C) := sSup (J.1 ∩ Icc a b)
  have ne (J : C) : (J.1 ∩ Icc a b).Nonempty := by
    obtain ⟨_,x,hx,rfl⟩ := J
    exact ⟨x,mem_connectedComponentIn hx.1,hx.2⟩
  have below (J : C) : BddBelow (J.1 ∩ Icc a b) := ⟨a,fun _ h => h.2.1⟩
  have above (J : C) : BddAbove (J.1 ∩ Icc a b) := ⟨b,fun _ h => h.2.2⟩
  have ends (J : C) : a ≤ c J ∧ c J ≤ d J ∧ d J ≤ b :=
    ⟨le_csInf (ne J) fun _ h => h.2.1,csInf_le_csSup (ne J) (below J) (above J),
      csSup_le (ne J) fun _ h => h.2.2⟩
  have inner (J : C) : Ioo (c J) (d J) ⊆ J.1 := by
    have oc : (J.1 ∩ Icc a b).OrdConnected := by
      refine OrdConnected.inter ?_ ordConnected_Icc
      obtain ⟨_,x,hx,rfl⟩ := J
      exact isPreconnected_connectedComponentIn.ordConnected
    exact (IsConnected.Ioo_csInf_csSup_subset ⟨ne J,oc.isPreconnected⟩ (below J) (above J)).trans inter_subset_left
  have dJ : Pairwise (Function.onFun Disjoint fun J : C => Ioo (c J) (d J)) := fun J K h =>
    (dis J.2 K.2 fun e => h (Subtype.ext e)).mono (inner J) (inner K)
  have inO (J : C) : J.1 ⊆ O := by
    obtain ⟨_,x,hx,rfl⟩ := J
    exact connectedComponentIn_subset _ _
  -- the growth over one component; the single points `a` and `b` carry no growth
  have growth (J : C) : ν (J.1 ∩ Icc a b) ≤ ENNReal.ofReal (f (d J) - f (c J)) := by
    obtain ⟨h1,h2,h3⟩ := ends J
    have hcI : c J ∈ Icc a b := ⟨h1,h2.trans h3⟩
    have hdI : d J ∈ Icc a b := ⟨h1.trans h2,h3⟩
    have point : ν {c J} = 0 := by
      refine nonpos_iff_eq_zero.mp (ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_)
      rw [zero_add]
      obtain ⟨ρ,hρ,H⟩ := ac η (by exact_mod_cast hη)
      rcases h1.eq_or_lt with h | h
      · calc
          ν {c J} ≤ ν (Icc a (c J)) := measure_mono (by simp [h1])
          _ = 0 := by rw [hν _ hcI,← h]; simp
          _ ≤ _ := bot_le
      · let z := max a (c J - ρ)
        have hz : z < c J := max_lt h (by linarith)
        have hza : a ≤ z := le_max_left _ _
        have hzI : z ∈ Icc a b := ⟨hza,hz.le.trans hcI.2⟩
        have g := H.sum {()} (fun _ => z) (fun _ => c J) (fun _ _ => ⟨hza,hz.le,hcI.2⟩)
          (by simp) (by simpa using by linarith [le_max_right a (c J - ρ)])
        rw [Finset.sum_singleton] at g
        calc
          ν {c J} ≤ ν (Icc a (c J) \ Icc a z) :=
            measure_mono (by simp [h1,hz])
          _ = ENNReal.ofReal (f (c J) - f a) - ENNReal.ofReal (f z - f a) := by
            rw [measure_sdiff (Icc_subset_Icc_right hz.le) measurableSet_Icc.nullMeasurableSet
              (measure_ne_top _ _),hν _ hcI,hν _ hzI]
          _ = ENNReal.ofReal (f (c J) - f z) := by
            rw [← ENNReal.ofReal_sub _ (sub_nonneg.mpr
              (hm (left_mem_Icc.mpr (hza.trans hzI.2)) hzI hza))]
            congr 1; ring
          _ ≤ _ := by
            rw [← ENNReal.ofReal_coe_nnreal]
            exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans g)
    calc
      _ ≤ ν ({c J} ∪ (Icc a (d J) \ Icc a (c J))) := by
        apply measure_mono
        intro x hx
        have hl : c J ≤ x := csInf_le (below J) hx
        have hr : x ≤ d J := le_csSup (above J) hx
        rcases hl.eq_or_lt with h | h
        · exact Or.inl h.symm
        · exact Or.inr ⟨⟨hx.2.1,hr⟩,fun h' => h'.2.not_gt h⟩
      _ ≤ ν {c J} + ν (Icc a (d J) \ Icc a (c J)) := measure_union_le _ _
      _ = ENNReal.ofReal (f (d J) - f a) - ENNReal.ofReal (f (c J) - f a) := by
        rw [point,zero_add,measure_sdiff (Icc_subset_Icc_right h2)
          measurableSet_Icc.nullMeasurableSet (measure_ne_top _ _),hν _ hdI,hν _ hcI]
      _ = _ := by
        rw [← ENNReal.ofReal_sub _ (sub_nonneg.mpr
          (hm (left_mem_Icc.mpr (h1.trans hcI.2)) hcI h1))]
        congr 1; ring
  calc
    ν (B ∩ Icc a b) ≤ ν (⋃ J : C, J.1 ∩ Icc a b) := by
      apply measure_mono
      intro x hx
      exact mem_iUnion.mpr ⟨⟨_,x,⟨hBO hx.1,hx.2⟩,rfl⟩,mem_connectedComponentIn (hBO hx.1),hx.2⟩
    _ ≤ ∑' J : C, ν (J.1 ∩ Icc a b) := measure_iUnion_le _
    _ ≤ ∑' J : C, ENNReal.ofReal (f (d J) - f (c J)) := tsum_le_tsum growth
    _ ≤ ε := by
      -- any finitely many of these numbers have a sum of at most `ε`
      rw [tsum_eq_iSup_sum]
      refine iSup_le fun s => ?_
      have pos (J : C) : 0 ≤ f (d J) - f (c J) := sub_nonneg.mpr
        (hm ⟨(ends J).1,(ends J).2.1.trans (ends J).2.2⟩
          ⟨(ends J).1.trans (ends J).2.1,(ends J).2.2⟩ (ends J).2.1)
      rw [← ENNReal.ofReal_sum_of_nonneg fun J _ => pos J,← ENNReal.ofReal_coe_nnreal]
      apply ENNReal.ofReal_le_ofReal
      have len : ENNReal.ofReal (∑ J ∈ s, (d J - c J)) ≤ ENNReal.ofReal δ := by
        rw [ENNReal.ofReal_sum_of_nonneg fun J _ => sub_nonneg.mpr (ends J).2.1]
        simp only [← Real.volume_Ioo]
        rw [← measure_biUnion_finset (fun J _ K _ h => dJ h) fun _ _ => measurableSet_Ioo]
        exact (measure_mono (iUnion₂_subset fun J _ => (inner J).trans (inO J))).trans hO.le
      have := hδ.sum s c d (fun J _ => ends J) (fun J _ K _ h => dJ h)
        ((ENNReal.ofReal_le_ofReal_iff hd.le).mp len)
      exact (Finset.sum_le_sum fun J _ => le_abs_self _).trans this

/-- ana.lebesgue.absolutely-continuous.proof, step 2: (1) implies (2) for an increasing
function. The density comes from the Radon-Nikodym theorem. -/
theorem increasing {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} (hm : MonotoneOn f (Icc a b))
    (ac : AbsCont f a b) : ∃ g, (∀ x, 0 ≤ g x) ∧ IsIntegralOf f g a b := by
  obtain ⟨s,-,-,fin,hν⟩ := growthMeasure hab hm ac
  set ν := (volume.restrict (Ioc (f a) (f b))).map s
  have abs := growthAC hm ac hν
  let g x := ((ν.restrict (Icc a b)).rnDeriv volume x).toReal
  refine ⟨g,fun _ => ENNReal.toReal_nonneg,Measure.integrable_toReal_rnDeriv.integrableOn,?_⟩
  intro x hx
  rw [intervalIntegral.integral_of_le hx.1,← integral_Icc_eq_integral_Ioc,
    Measure.setIntegral_toReal_rnDeriv abs,measureReal_def,Measure.restrict_apply measurableSet_Icc,
    inter_eq_left.mpr (Icc_subset_Icc_right hx.2),hν x hx,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (hm (left_mem_Icc.mpr hab) hx hx.1))]
  ring

/-- Suprema over independent choices: if all sums of choices are bounded, so is the sum of
the suprema. -/
private lemma sumSup {ι κ : Type*} [Nonempty κ] (S : ι → κ → ENNReal) (s : Finset ι) (E : ENNReal) :
    ∀ A, (∀ p : ι → κ, A + ∑ i ∈ s, S i (p i) ≤ E) → A + ∑ i ∈ s, ⨆ k, S i k ≤ E := by
  classical
  induction s using Finset.induction_on with
  | empty => intro A h; simpa using h fun _ => Classical.arbitrary κ
  | insert i s hi ih =>
    intro A h
    rw [Finset.sum_insert hi,add_left_comm,ENNReal.iSup_add]
    refine iSup_le fun k => ?_
    rw [← add_assoc]
    refine ih _ fun p => ?_
    have := h (Function.update p i k)
    have same : ∑ j ∈ s, S j (Function.update p i k j) = ∑ j ∈ s, S j (p j) :=
      Finset.sum_congr rfl fun j hj => by
        rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]
    rw [Finset.sum_insert hi,Function.update_self,same] at this
    rwa [add_comm (S i k),add_assoc]

/-- Step 3: divisions of finitely many disjoint intervals together form finitely many disjoint
intervals of the same total length. So the variation obeys the same `δ`. -/
private lemma variationSum {a b ε δ : ℝ} {f : ℝ → ℝ} (h : Controls f a b ε δ)
    {ι : Type*} (s : Finset ι) (x y : ι → ℝ)
    (hs : ∀ i ∈ s, a ≤ x i ∧ x i ≤ y i ∧ y i ≤ b)
    (hd : (s : Set ι).PairwiseDisjoint fun i => Ioo (x i) (y i))
    (hl : (∑ i ∈ s, (y i - x i)) ≤ δ) :
    (∑ i ∈ s, eVariationOn f (Icc (x i) (y i))) ≤ ENNReal.ofReal ε := by
  classical
  -- clamp a sequence of points to the interval with index `i`
  let P := ℕ × {u : ℕ → ℝ // Monotone u}
  have : Nonempty P := ⟨0,fun _ => 0,monotone_const⟩
  let w (i : ι) (p : P) (j : ℕ) := max (x i) (min (p.2.1 j) (y i))
  let S (i : ι) (p : P) := ∑ j ∈ Finset.range p.1, edist (f (w i p (j+1))) (f (w i p j))
  have wm (i p) : Monotone (w i p) := fun _ _ h =>
    max_le_max le_rfl (min_le_min_right _ (p.2.2 h))
  have wI (i) (hi : i ∈ s) (p j) : w i p j ∈ Icc (x i) (y i) :=
    ⟨le_max_left _ _,max_le (hs i hi).2.1 (min_le_right _ _)⟩
  have le : (∑ i ∈ s, eVariationOn f (Icc (x i) (y i))) ≤ ∑ i ∈ s, ⨆ p, S i p := by
    refine Finset.sum_le_sum fun i hi => iSup_le ?_
    rintro ⟨n,u,hu,hI⟩
    refine le_iSup_of_le (⟨n,u,hu⟩ : P) (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
    simp only [w,min_eq_left (hI _).2,max_eq_right (hI _).1]
  refine le.trans ?_
  have := sumSup S s (ENNReal.ofReal ε) 0 fun p => ?_
  · simpa using this
  rw [zero_add]
  let T := s.sigma fun i => Finset.range (p i).1
  have key := h.sum T (fun q => w q.1 (p q.1) q.2) (fun q => w q.1 (p q.1) (q.2+1)) (by
      rintro ⟨i,j⟩ hq
      have hi := (Finset.mem_sigma.mp hq).1
      exact ⟨(hs i hi).1.trans (wI i hi _ _).1,wm i _ (Nat.le_succ j),
        (wI i hi _ _).2.trans (hs i hi).2.2⟩) (by
      rintro ⟨i,j⟩ hq ⟨i',j'⟩ hq' hne
      have hi := (Finset.mem_sigma.mp (Finset.mem_coe.mp hq)).1
      have hi' := (Finset.mem_sigma.mp (Finset.mem_coe.mp hq')).1
      by_cases e : i = i'
      · subst e
        have hj : j ≠ j' := fun e => hne (by rw [e])
        exact (wm i (p i)).pairwise_disjoint_on_Ioo_succ hj
      · exact (hd hi hi' e).mono (Ioo_subset_Ioo (wI i hi _ _).1 (wI i hi _ _).2)
          (Ioo_subset_Ioo (wI i' hi' _ _).1 (wI i' hi' _ _).2)) (by
      rw [Finset.sum_sigma]
      refine le_trans (Finset.sum_le_sum fun i hi => ?_) hl
      rw [Finset.sum_range_sub (w i (p i))]
      linarith [(wI i hi (p i) (p i).1).2,(wI i hi (p i) 0).1])
  rw [Finset.sum_sigma] at key
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal key)
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun j _ => abs_nonneg _]
  exact Finset.sum_congr rfl fun j _ => by rw [edist_dist,Real.dist_eq]

/-- Step 3: the variation is finite. Divide into intervals shorter than `δ`. -/
private lemma finiteVariation {a b δ : ℝ} {f : ℝ → ℝ} (hδ : 0 < δ) (h : Controls f a b 1 δ)
    {v : ℝ} (hv : v ≤ b) (n : ℕ) :
    ∀ u, a ≤ u → u ≤ v → v - u ≤ n * δ → eVariationOn f (Icc u v) ≤ n := by
  have short (u v) (h1 : a ≤ u) (h2 : u ≤ v) (h3 : v ≤ b) (h4 : v - u ≤ δ) :
      eVariationOn f (Icc u v) ≤ 1 := by
    simpa using variationSum h {()} (fun _ => u) (fun _ => v) (fun _ _ => ⟨h1,h2,h3⟩)
      (by simp) (by simpa using h4)
  induction n with
  | zero =>
    intro u _ h2 h3
    have : u = v := by
      rw [Nat.cast_zero,zero_mul] at h3
      linarith
    subst this
    rw [Icc_self,eVariationOn.subsingleton f subsingleton_singleton]
    exact bot_le
  | succ n ih =>
    intro u h1 h2 h3
    push_cast at h3 ⊢
    by_cases h4 : v - u ≤ δ
    · exact (short u v h1 h2 hv h4).trans le_add_self
    · push Not at h4
      have add := eVariationOn.Icc_add_Icc f (s := univ) (show u ≤ u+δ by linarith)
        (show u+δ ≤ v by linarith) (mem_univ _)
      simp only [univ_inter] at add
      rw [← add,add_comm]
      exact add_le_add (ih _ (by linarith) (by linarith) (by linarith))
        (short _ _ h1 (by linarith) (by linarith) (by linarith))

/-- ana.lebesgue.absolutely-continuous.proof, step 3: (1) implies (2). Write `f` as the
difference of the increasing functions `V` and `V - f`. -/
theorem acToIntegral {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} (ac : AbsCont f a b) :
    ∃ g, IsIntegralOf f g a b := by
  obtain ⟨ρ,hρ,h1⟩ := ac 1 one_pos
  obtain ⟨n,hn⟩ := exists_nat_ge ((b-a)/ρ)
  have fin (u v) (hu : a ≤ u) (huv : u ≤ v) (hv : v ≤ b) : eVariationOn f (Icc u v) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (finiteVariation hρ h1 hv n u hu huv ?_)
    rw [div_le_iff₀ hρ] at hn
    linarith
  let V x := (eVariationOn f (Icc a x)).toReal
  have diff (x y) (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ b) :
      V y - V x = (eVariationOn f (Icc x y)).toReal := by
    have add := eVariationOn.Icc_add_Icc f (s := univ) hx hxy (mem_univ _)
    simp only [univ_inter] at add
    simp only [V]
    rw [← add,ENNReal.toReal_add (fin _ _ le_rfl hx (hxy.trans hy)) (fin _ _ hx hxy hy)]
    ring
  have dom (x y) (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ b) : |f y - f x| ≤ V y - V x := by
    rw [diff x y hx hxy hy,← Real.dist_eq,dist_edist]
    exact ENNReal.toReal_mono (fin _ _ hx hxy hy)
      (eVariationOn.edist_le f (right_mem_Icc.mpr hxy) (left_mem_Icc.mpr hxy))
  have mV : MonotoneOn V (Icc a b) := fun x hx y hy hxy =>
    sub_nonneg.mp ((abs_nonneg _).trans (dom x y hx.1 hxy hy.2))
  have mW : MonotoneOn (fun x => V x - f x) (Icc a b) := fun x hx y hy hxy => by
    have := (le_abs_self _).trans (dom x y hx.1 hxy hy.2)
    simp only
    linarith
  -- `V` is absolutely continuous with the same `δ`
  have cV {ε δ : ℝ} (he : 0 ≤ ε) (h : Controls f a b ε δ) : Controls V a b ε δ := by
    intro s x y hs hd hl
    have hs' : ∀ i ∈ s, a ≤ x i ∧ x i ≤ y i ∧ y i ≤ b :=
      fun i hi => ⟨(hs i hi).1,(hs i hi).2.1.le,(hs i hi).2.2⟩
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (variationSum h s x y hs' hd hl)
    rw [ENNReal.toReal_ofReal he,ENNReal.toReal_sum fun i hi =>
      fin _ _ (hs' i hi).1 (hs' i hi).2.1 (hs' i hi).2.2] at this
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i hi => ?_)) this
    obtain ⟨k1,k2,k3⟩ := hs' i hi
    rw [diff _ _ k1 k2 k3,abs_of_nonneg ENNReal.toReal_nonneg]
  have aV : AbsCont V a b := fun ε he =>
    let ⟨δ,hd,h⟩ := ac ε he
    ⟨δ,hd,cV he.le h⟩
  have aW : AbsCont (fun x => V x - f x) a b := by
    intro ε he
    obtain ⟨δ,hd,h⟩ := ac (ε/2) (half_pos he)
    refine ⟨δ,hd,fun s x y hs hds hl => ?_⟩
    have e1 := cV (half_pos he).le h s x y hs hds hl
    have e2 := h s x y hs hds hl
    calc
      _ ≤ ∑ i ∈ s, (|V (y i) - V (x i)| + |f (y i) - f (x i)|) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [sub_sub_sub_comm]
        exact abs_sub _ _
      _ ≤ ε := by rw [Finset.sum_add_distrib]; linarith
  obtain ⟨g,-,ig,hg⟩ := increasing hab mV aV
  obtain ⟨k,-,ik,hk⟩ := increasing hab mW aW
  refine ⟨fun x => g x - k x,ig.sub ik,fun x hx => ?_⟩
  have int {φ : ℝ → ℝ} (hφ : IntegrableOn φ (Icc a b)) : IntervalIntegrable φ volume a x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hx.1).mpr
      (hφ.mono_set (Icc_subset_Icc_right hx.2))
  rw [intervalIntegral.integral_sub (int ig) (int ik)]
  have e1 := hg x hx
  have e2 := hk x hx
  simp only at e2
  linarith

/-- ana.lebesgue.absolutely-continuous.proof, step 4: the derivative is `g` almost everywhere,
by Lebesgue's differentiation theorem for `g` extended by zero. -/
theorem derivative {a b : ℝ} {f g : ℝ → ℝ} (h : IsIntegralOf f g a b) :
    ∀ᵐ x ∂volume.restrict (Icc a b), HasDerivAt f (g x) x := by
  obtain ⟨ig,hf⟩ := h
  let G := (Icc a b).indicator g
  have iG : Integrable G := (integrable_indicator_iff measurableSet_Icc).mpr ig
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm,ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [Differentiation.differentiation volume (fun x r => iG.integrableOn (s := Metric.ball x r))]
    with x hx hxI
  have hxc := Ioo_subset_Icc_self hxI
  have Gx : G x = g x := indicator_of_mem hxc g
  let A r := ⨍ y in Metric.ball x r, ‖G y - G x‖
  have lim : Tendsto (fun y => 2 * A |y - x|) (𝓝[≠] x) (𝓝 0) := by
    have t : Tendsto (fun y => |y - x|) (𝓝[≠] x) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · have : Tendsto (fun y => |y - x|) (𝓝 x) (𝓝 |x - x|) :=
          (continuous_abs.comp (continuous_id.sub continuous_const)).tendsto x
        rw [sub_self,abs_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with y hy
        exact abs_pos.mpr (sub_ne_zero.mpr hy)
    have := (hx.1.comp t).const_mul 2
    rwa [mul_zero] at this
  rw [hasDerivAt_iff_tendsto_slope]
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ lim)
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hxI.1 hxI.2)] with y hy hyI
  have hne : y - x ≠ 0 := sub_ne_zero.mpr hy
  have hr : 0 < |y - x| := abs_pos.mpr hne
  have int (z) (hz : z ∈ Icc a b) : IntervalIntegrable g volume a z :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hz.1).mpr
      (ig.mono_set (Icc_subset_Icc_right hz.2))
  have rep : f y - f x - g x * (y - x) = ∫ t in x..y, (G t - G x) := by
    rw [intervalIntegral.integral_sub iG.intervalIntegrable intervalIntegrable_const,
      intervalIntegral.integral_const,smul_eq_mul,Gx,hf y hyI,hf x hxc,add_sub_add_left_eq_sub,
      intervalIntegral.integral_interval_sub_left (int y hyI) (int x hxc),mul_comm (y-x)]
    congr 1
    refine intervalIntegral.integral_congr fun t ht => ?_
    exact (indicator_of_mem (uIcc_subset_Icc hxc hyI ht) g).symm
  have iB : IntegrableOn (fun t => ‖G t - G x‖) (Metric.closedBall x |y - x|) :=
    (iG.integrableOn.sub (integrableOn_const measure_closedBall_lt_top.ne)).norm
  have sub : uIoc x y ⊆ Metric.closedBall x |y - x| := by
    intro t ht
    rw [Metric.mem_closedBall,Real.dist_eq]
    exact abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc ht)
  have ball : Metric.ball x |y - x| =ᵐ[volume] Metric.closedBall x |y - x| :=
    ae_eq_of_subset_of_measure_ge Metric.ball_subset_closedBall
      (Measure.addHaar_closedBall_eq_addHaar_ball _ _ _).le
      measurableSet_ball.nullMeasurableSet measure_closedBall_lt_top.ne
  have bound : |f y - f x - g x * (y - x)| ≤ 2 * |y - x| * A |y - x| := by
    calc
      _ ≤ ∫ t in uIoc x y, ‖G t - G x‖ := by
        rw [rep]
        exact intervalIntegral.norm_integral_le_integral_norm_uIoc
      _ ≤ ∫ t in Metric.closedBall x |y - x|, ‖G t - G x‖ :=
        setIntegral_mono_set iB (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall sub)
      _ = ∫ t in Metric.ball x |y - x|, ‖G t - G x‖ := by rw [Measure.restrict_congr_set ball]
      _ = _ := by
        simp only [A]
        rw [setAverage_eq,Real.volume_real_ball hr.le,smul_eq_mul,
          mul_inv_cancel_left₀ (by positivity)]
  rw [Real.norm_eq_abs,slope_def_field,
    show (f y - f x)/(y-x) - g x = (f y - f x - g x * (y-x))/(y-x) by field_simp,abs_div,
    div_le_iff₀ hr]
  linarith

/-- ana.lebesgue.absolutely-continuous.proof. A function on `[a, b]` is absolutely continuous
exactly if it is the integral of an integrable `g`, and then its derivative is `g x` at almost
every `x`, for every such `g`. -/
theorem absolutelyContinuous {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    (AbsCont f a b ↔ ∃ g, IsIntegralOf f g a b) ∧
      ∀ g, IsIntegralOf f g a b →
        ∀ᵐ x ∂volume.restrict (Icc a b), HasDerivAt f (g x) x :=
  ⟨⟨acToIntegral hab,fun ⟨_,hg,hf⟩ => integralToAC hg hf⟩,fun _ h => derivative h⟩

end Arche.Lessons.LebesgueMeasure.AbsolutelyContinuous
