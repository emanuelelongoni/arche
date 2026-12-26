import Arche.Lessons.RiemannIntegral.Defs

noncomputable section
namespace Arche.Lessons.Astra.AnaIntegrateAnalysis1.Riemann
open MeasureTheory Set Filter Topology
open Arche.Lessons.RiemannIntegral.Defs hiding Integrable integral
open scoped ENNReal

variable {a b : ℝ} {f : ℝ → ℝ}

/-- Assign each boundary point to the piece on the left. -/
theorem steps (h : Bounded f a b) (p : Partition a b) :
    ∃ l u : ℝ → ℝ, Measurable l ∧ Measurable u ∧ Integrable l ∧ Integrable u ∧
      l ≤ (Ioc a b).indicator f ∧ (Ioc a b).indicator f ≤ u ∧
      (∫ x, l x) = lower f p ∧ (∫ x, u x) = upper f p := by
  induction p with
  | @one x y e =>
    let g (c : ℝ) := (Ioc x y).indicator (fun _ => c)
    have m (c) : Measurable (g c) := measurable_const.indicator measurableSet_Ioc
    have i (c) : Integrable (g c) :=
      (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const measure_Ioc_lt_top.ne)
    have v (c) : (∫ t, g c t) = c * (y - x) := by
      unfold g
      rw [integral_indicator_const c measurableSet_Ioc,
        Real.volume_real_Ioc_of_le e.le, smul_eq_mul, mul_comm]
    refine ⟨_, _, m (lo f x y), m (hi f x y), i _, i _, ?_, ?_, v _, v _⟩
    · intro t
      by_cases k : t ∈ Ioc x y
      · simpa [g,k] using (h.bounds (Ioc_subset_Icc_self k)).1
      · simp [g,k]
    · intro t
      by_cases k : t ∈ Ioc x y
      · simpa [g,k] using (h.bounds (Ioc_subset_Icc_self k)).2
      · simp [g,k]
  | @join x y z p q L R =>
    obtain ⟨l,u,ml,mu,il,iu,le,ue,vl,vu⟩ := L (h.sub le_rfl q.lt.le)
    obtain ⟨r,v,mr,mv,ir,iv,re,ve,vr,vv⟩ := R (h.sub p.lt.le le_rfl)
    rw [← Ioc_union_Ioc_eq_Ioc p.lt.le q.lt.le,
      indicator_union_of_disjoint (Ioc_disjoint_Ioc_of_le le_rfl)]
    refine ⟨_, _, ml.add mr, mu.add mv, il.add ir, iu.add iv, add_le_add le re,
      add_le_add ue ve, ?_, ?_⟩
    · simp only [Pi.add_apply]; rw [integral_add il ir,vl,vr]; rfl
    · simp only [Pi.add_apply]; rw [integral_add iu iv,vu,vv]; rfl

/-- Countable envelopes replace a sequence of nested refinements. -/
theorem squeeze (h : RiemannIntegral.Defs.Integrable f a b) :
    Integrable ((Ioc a b).indicator f) := by
  let g := (Ioc a b).indicator f
  choose p hp using fun n : ℕ => h.2 (1 / ((n : ℝ) + 1)) (by positivity)
  choose l u ml mu il iu ll uu vl vu using fun n => steps h.1 (p n)
  let L := fun x => ⨆ n, l n x
  let U := fun x => ⨅ n, u n x
  have lg : L ≤ g := fun x => ciSup_le fun n => ll n x
  have gu : g ≤ U := fun x => le_ciInf fun n => uu n x
  have lL (n) : l n ≤ L := fun x =>
    le_ciSup (show BddAbove (range (fun i => l i x)) from
      ⟨g x, by rintro _ ⟨i,rfl⟩; exact ll i x⟩) n
  have Uu (n) : U ≤ u n := fun x =>
    ciInf_le (show BddBelow (range (fun i => u i x)) from
      ⟨g x, by rintro _ ⟨i,rfl⟩; exact uu i x⟩) n
  have between (w : ℝ → ℝ) (mw : Measurable w) (lw : L ≤ w) (wu : w ≤ U) :
      Integrable w := by
    apply ((il 0).abs.add (iu 0).abs).mono' mw.aestronglyMeasurable
    apply Eventually.of_forall
    intro x
    simp only [Real.norm_eq_abs, Pi.add_apply]
    exact abs_le.mpr ⟨by linarith [neg_abs_le (l 0 x),abs_nonneg (u 0 x),lL 0 x,lw x],
      by linarith [le_abs_self (u 0 x),abs_nonneg (l 0 x),Uu 0 x,wu x]⟩
  have iL := between L (Measurable.iSup ml) le_rfl (lg.trans gu)
  have iU := between U (Measurable.iInf mu) (lg.trans gu) le_rfl
  have nn : 0 ≤ U - L := sub_nonneg.mpr (lg.trans gu)
  have z : (∫ x, (U - L) x) = 0 := by
    refine le_antisymm ?_ (integral_nonneg nn)
    by_contra! hpos
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt hpos
    have H := integral_mono (iU.sub iL) ((iu n).sub (il n)) (sub_le_sub (Uu n) (lL n))
    simp only [Pi.sub_apply, integral_sub (iu n) (il n), vu, vl] at H hn
    exact (not_lt_of_ge H) ((hp n).trans hn)
  have E := (integral_eq_zero_iff_of_nonneg nn (iU.sub iL)).mp z
  apply iL.congr
  filter_upwards [E] with x hx
  exact le_antisymm (lg x) ((gu x).trans (sub_eq_zero.mp hx).le)

theorem agreement (h : RiemannIntegral.Defs.Integrable f a b) :
    IntegrableOn f (Icc a b) ∧ NullMeasurable f (volume.restrict (Icc a b)) ∧
      (∫ x in Icc a b, f x) = RiemannIntegral.Defs.integral f a b := by
  have i := squeeze h
  have H : IntegrableOn f (Icc a b) :=
    (integrableOn_Icc_iff_integrableOn_Ioc).mpr ((integrable_indicator_iff measurableSet_Ioc).mp i)
  refine ⟨H,H.aemeasurable.nullMeasurable,?_⟩
  rw [integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Ioc]
  symm
  apply h.unique
  intro p
  obtain ⟨l,u,_,_,il,iu,ll,uu,vl,vu⟩ := steps h.1 p
  rw [← vl, ← vu]
  exact ⟨integral_mono il i ll,integral_mono i iu uu⟩

theorem halfLine (hf : ∀ x ∈ Ici (0 : ℝ), 0 ≤ f x)
    (h : ∀ m : ℝ, 0 < m → RiemannIntegral.Defs.Integrable f 0 m) :
    Tendsto (fun m => ENNReal.ofReal (RiemannIntegral.Defs.integral f 0 m)) atTop
      (𝓝 (∫⁻ x in Ici 0, ENNReal.ofReal (f x))) := by
  let J := fun m : ℝ => ∫⁻ x in Icc 0 m, ENNReal.ofReal (f x)
  have M : Monotone J := fun i j hij => lintegral_mono_set (Icc_subset_Icc_right hij)
  have eq : (⋃ n : ℕ, Icc (0 : ℝ) n) = Ici 0 := by
    ext x
    simp only [mem_iUnion,mem_Icc,mem_Ici]
    exact ⟨fun ⟨_,hx,_⟩ => hx,fun hx => (exists_nat_ge x).imp fun _ h' => ⟨hx,h'⟩⟩
  have N : Monotone (fun n : ℕ => Icc (0 : ℝ) n) :=
    fun i j hij => Icc_subset_Icc_right (Nat.cast_le.mpr hij)
  rw [← eq,setLIntegral_iUnion_of_directed _ N.directed_le,
    show (⨆ n : ℕ, J n) = ⨆ m : ℝ, J m from le_antisymm
      (iSup_le fun _ => le_iSup J _) (iSup_le fun x => by
        obtain ⟨n,hn⟩ := exists_nat_ge x
        exact (M hn).trans (le_iSup (fun k : ℕ => J k) n))]
  apply (tendsto_atTop_iSup M).congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  obtain ⟨i,_,e⟩ := agreement (h m hm)
  rw [← e, ofReal_integral_eq_lintegral_ofReal i]
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact hf x hx.1

/-- Obtain the properties of the dust used here by covering the rationals
and cutting the remaining closed set to the prescribed measure. -/
theorem dust : ∃ F : Set ℝ, IsClosed F ∧ F ⊆ Icc (0 : ℝ) 1 ∧ volume.real F = 1/2 ∧
    ∀ q : ℚ, (q : ℝ) ∉ F := by
  let Q := range (fun q : ℚ => (q : ℝ))
  obtain ⟨U,hu,ho,hm⟩ := Q.exists_isOpen_le_add volume
    (show ENNReal.ofReal (1/2) ≠ 0 by positivity)
  rw [(countable_range _).measure_zero volume,zero_add] at hm
  let S := Icc (0 : ℝ) 1
  let A := S \ (S ∩ U)
  have hc : IsClosed A := by
    rw [show A = S \ U by unfold A; tauto_set]
    exact isClosed_Icc.sdiff ho
  have large : 1/2 ≤ volume.real A := by
    have H := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      ((measure_mono (inter_subset_right (s := S))).trans hm)
    rw [ENNReal.toReal_ofReal (by norm_num)] at H
    change volume.real (S ∩ U) ≤ 1/2 at H
    unfold A S
    rw [measureReal_sdiff inter_subset_left (measurableSet_Icc.inter ho.measurableSet),
      Real.volume_real_Icc_of_le zero_le_one]
    unfold S at H
    linarith
  let g := A.indicator (fun _ => (1 : ℝ))
  have D : A ⊆ S := sdiff_subset
  have i : Integrable g := (integrable_indicator_iff hc.measurableSet).mpr
    (integrableOn_const (measure_mono D |>.trans_lt measure_Icc_lt_top).ne)
  let G := fun t => ∫ x in (0 : ℝ)..t, g x
  have C : Continuous G := intervalIntegral.continuous_primitive
    (fun _ _ => i.intervalIntegrable) 0
  have v (t : ℝ) (ht : 0 ≤ t) : G t = volume.real (Icc 0 t ∩ A) := by
    unfold G g
    rw [intervalIntegral.integral_of_le ht, ← integral_Icc_eq_integral_Ioc,
      setIntegral_indicator hc.measurableSet, setIntegral_const, smul_eq_mul, mul_one]
  have z : G 0 = 0 := by simp [G]
  have e : G 1 = volume.real A := by rw [v 1 zero_le_one, inter_eq_self_of_subset_right D]
  obtain ⟨t,ht,eq⟩ := intermediate_value_Icc zero_le_one C.continuousOn
    (show (1/2 : ℝ) ∈ Icc (G 0) (G 1) by rw [z,e]; exact ⟨by norm_num,large⟩)
  refine ⟨_,isClosed_Icc.inter hc,inter_subset_right.trans D,(v t ht.1).symm.trans eq,?_⟩
  intro q hq
  exact hq.2.2 ⟨hq.2.1,hu (mem_range_self q)⟩

theorem lower_nonpos {F : Set ℝ} (hc : IsClosed F) (hq : ∀ q : ℚ, (q : ℝ) ∉ F)
    (p : Partition a b) (h : Bounded f a b)
    (e : f =ᵐ[volume.restrict (Icc a b)] F.indicator 1) :
    lower f p ≤ 0 := by
  induction p with
  | @one x y hxy =>
    obtain ⟨q,hx,hy⟩ := exists_rat_btwn hxy
    have pos := (isOpen_Ioo.inter hc.isOpen_compl).measure_pos volume
      (show (Ioo x y ∩ Fᶜ).Nonempty from ⟨q,⟨hx,hy⟩,hq q⟩)
    have sub : Ioo x y ∩ Fᶜ ⊆ Icc x y := inter_subset_left.trans Ioo_subset_Icc_self
    obtain ⟨t,ht,et⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae pos.ne'
      (ae_restrict_of_ae_restrict_of_subset sub e)
    have l := (h.bounds (sub ht)).1
    rw [et,indicator_of_notMem ht.2] at l
    exact mul_nonpos_of_nonpos_of_nonneg l (sub_nonneg.mpr hxy.le)
  | join p q L R =>
    exact add_nonpos (L (h.sub le_rfl q.lt.le)
      (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right q.lt.le) e))
      (R (h.sub p.lt.le le_rfl)
      (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left p.lt.le) e))

theorem counterexample :
    ∃ f : ℝ → ℝ, IntegrableOn f (Icc 0 1) ∧ (∫ x in Icc (0 : ℝ) 1, f x) = 1/2 ∧
      ∀ g, g =ᵐ[volume.restrict (Icc 0 1)] f → ¬ RiemannIntegral.Defs.Integrable g 0 1 := by
  obtain ⟨F,hc,sub,v,hq⟩ := dust
  have i : Integrable (F.indicator (fun _ => (1 : ℝ))) :=
    (integrable_indicator_iff hc.measurableSet).mpr
      (integrableOn_const (measure_mono sub |>.trans_lt measure_Icc_lt_top).ne)
  have E : (∫ x in Icc (0 : ℝ) 1, F.indicator (fun _ => (1 : ℝ)) x) = 1/2 := by
    rw [setIntegral_indicator hc.measurableSet, inter_eq_self_of_subset_right sub,
      setIntegral_const, smul_eq_mul, mul_one,v]
  refine ⟨_,i.integrableOn,E,?_⟩
  intro g eg hg
  have H := (agreement hg).2.2.symm.trans ((integral_congr_ae eg).trans E)
  have L : RiemannIntegral.Defs.integral g 0 1 ≤ 0 := by
    rw [RiemannIntegral.Defs.integral, ite_eq_left zero_lt_one]
    apply csSup_le ⟨_, mem_range_self (Partition.one zero_lt_one)⟩
    rintro _ ⟨p,rfl⟩
    exact lower_nonpos hc hq p hg.1 eg
  linarith

/-- ana.integrate.riemann.proof, all three parts. -/
theorem riemann :
    (∀ a b : ℝ, a < b → ∀ f : ℝ → ℝ, RiemannIntegral.Defs.Integrable f a b →
      IntegrableOn f (Icc a b) ∧ NullMeasurable f (volume.restrict (Icc a b)) ∧
        (∫ x in Icc a b, f x) = RiemannIntegral.Defs.integral f a b) ∧
    (∀ f : ℝ → ℝ, (∀ x ∈ Ici (0 : ℝ), 0 ≤ f x) →
      (∀ m : ℝ, 0 < m → RiemannIntegral.Defs.Integrable f 0 m) →
      Tendsto (fun m => ENNReal.ofReal (RiemannIntegral.Defs.integral f 0 m)) atTop
        (𝓝 (∫⁻ x in Ici 0, ENNReal.ofReal (f x)))) ∧
    (∃ f : ℝ → ℝ, IntegrableOn f (Icc 0 1) ∧ (∫ x in Icc (0 : ℝ) 1, f x) = 1/2 ∧
      ∀ g, g =ᵐ[volume.restrict (Icc 0 1)] f → ¬ RiemannIntegral.Defs.Integrable g 0 1) :=
  ⟨fun _ _ _ _ => agreement, fun _ => halfLine, counterexample⟩

end Arche.Lessons.Astra.AnaIntegrateAnalysis1.Riemann
