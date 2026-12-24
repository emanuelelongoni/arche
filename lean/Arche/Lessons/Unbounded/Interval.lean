import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Basic.Real.Pointwise
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Algebra.Order.Group.Pointwise.Bounds
import Mathlib.Tactic

/-!
# Functions that are integrals of a square-integrable derivative

Shared helper for `ana.unbounded.momentum.proof` and its neighbours: the space `W(I)` for an open
interval `I`, and integration by parts on it. The closed interval of the atom is `closure I`, and
its endpoints are the points of `frontier I`. The Hilbert space `L²(I)` is `L2 I`.
Mathlib's inner product is linear in the second variable: `⟪f, g⟫ = ∫ conj f * g`.
-/

open MeasureTheory Set Filter Topology ComplexConjugate Pointwise

noncomputable section

namespace Arche.Lessons.Unbounded.Interval

local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- The Hilbert space `L²(I)` for the Lebesgue measure on `I`. -/
abbrev L2 (I : Set ℝ) := Lp ℂ 2 (volume.restrict I)

/-- `I` is a nonempty open interval, bounded or not. -/
structure OpenInterval (I : Set ℝ) : Prop where
  isOpen : IsOpen I
  conn : I.OrdConnected
  nonempty : I.Nonempty

/-- `F` is a continuous function on the closed interval `closure I`, `f` is its class in `L²(I)`,
and `F y - F x = ∫ₓʸ g` for all `x < y` in the closed interval. So `f ∈ W(I)` and `f' = g`. -/
structure Prim (I : Set ℝ) (F : ℝ → ℂ) (f g : L2 I) : Prop where
  cont : ContinuousOn F (closure I)
  ae : f =ᵐ[volume.restrict I] F
  eq : ∀ x ∈ closure I, ∀ y ∈ closure I, x < y → F y - F x = ∫ t in x..y, g t

/-! ### Integration by parts for complex functions -/

theorem ac_of_integral {f : ℝ → ℂ} {a b : ℝ} (hf : IntervalIntegrable f volume a b) :
    AbsolutelyContinuousOnInterval (fun x => ∫ t in a..x, f t) a b := by
  have h1 := (show IntervalIntegrable (fun t => RCLike.re (f t)) volume a b from
    ⟨hf.1.re, hf.2.re⟩).absolutelyContinuousOnInterval_intervalIntegral (c := a) left_mem_uIcc
  have h2 := (show IntervalIntegrable (fun t => RCLike.im (f t)) volume a b from
    ⟨hf.1.im, hf.2.im⟩).absolutelyContinuousOnInterval_intervalIntegral (c := a) left_mem_uIcc
  have l : LipschitzWith 1 (fun t : ℝ => (t : ℂ)) := Complex.isometry_ofReal.lipschitzWith
  refine ((l.comp_absolutelyContinuousOnInterval h1).add
    ((l.comp_absolutelyContinuousOnInterval h2).const_smul Complex.I)).congr fun x hx => ?_
  have hx' : IntervalIntegrable f volume a x := hf.mono_set (uIcc_subset_uIcc_left hx)
  have e1 : ∫ t in a..x, RCLike.re (f t) = RCLike.re (∫ t in a..x, f t) :=
    Complex.reCLM.intervalIntegral_comp_comm hx'
  have e2 : ∫ t in a..x, RCLike.im (f t) = RCLike.im (∫ t in a..x, f t) :=
    Complex.imCLM.intervalIntegral_comp_comm hx'
  change ((∫ t in a..x, RCLike.re (f t) : ℝ) : ℂ) +
    Complex.I * ((∫ t in a..x, RCLike.im (f t) : ℝ) : ℂ) = _
  rw [e1, e2, mul_comm]
  exact Complex.re_add_im _

/-- Integration by parts for two integrals of integrable functions. -/
theorem parts {F G f g : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (hf : IntervalIntegrable f volume a b)
    (hg : IntervalIntegrable g volume a b) (hF : ∀ x ∈ Icc a b, F x - F a = ∫ t in a..x, f t)
    (hG : ∀ x ∈ Icc a b, G x - G a = ∫ t in a..x, g t) :
    ∫ t in a..b, (f t * G t + F t * g t) = F b * G b - F a * G a := by
  have acF : AbsolutelyContinuousOnInterval F a b := by
    have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ => F a) a b :=
      (LipschitzWith.const (F a)).lipschitzOnWith.absolutelyContinuousOnInterval
    refine (hc.add (ac_of_integral hf)).congr fun x hx => ?_
    rw [uIcc_of_le hab] at hx
    change F a + ∫ t in a..x, f t = F x
    rw [← hF x hx]; ring
  have acG : AbsolutelyContinuousOnInterval G a b := by
    have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ => G a) a b :=
      (LipschitzWith.const (G a)).lipschitzOnWith.absolutelyContinuousOnInterval
    refine (hc.add (ac_of_integral hg)).congr fun x hx => ?_
    rw [uIcc_of_le hab] at hx
    change G a + ∫ t in a..x, g t = G x
    rw [← hG x hx]; ring
  have hint : IntervalIntegrable (fun t => f t * G t + F t * g t) volume a b :=
    (hf.mul_continuousOn acG.continuousOn).add (hg.continuousOn_mul acF.continuousOn)
  have hne : ∀ c : ℝ, ∀ᵐ x : ℝ, x ≠ c := fun c => by simp [ae_iff, measure_singleton]
  have deriv : ∀ {F f : ℝ → ℂ}, IntervalIntegrable f volume a b →
      (∀ x ∈ Icc a b, F x - F a = ∫ t in a..x, f t) →
      ∀ᵐ x, x ∈ uIcc a b → HasDerivAt F (f x) x := by
    intro F f hf hF
    filter_upwards [hf.ae_hasDerivAt_integral, hne a, hne b] with x hx h1 h2 hm
    have hm' := hm
    rw [uIcc_of_le hab] at hm'
    have hn : Icc a b ∈ 𝓝 x :=
      Icc_mem_nhds (lt_of_le_of_ne hm'.1 (Ne.symm h1)) (lt_of_le_of_ne hm'.2 h2)
    refine ((hx hm a left_mem_uIcc).const_add (F a)).congr_of_eventuallyEq ?_
    filter_upwards [hn] with y hy
    rw [← hF y hy]; ring
  have ac := (acF.smul acG).sub (ac_of_integral hint)
  obtain ⟨C, hC⟩ := ac.const_of_ae_hasDerivAt_zero (by
    filter_upwards [deriv hf hF, deriv hg hG, hint.ae_hasDerivAt_integral] with x h1 h2 h3 hm
    have h := ((h1 hm).mul (h2 hm)).sub (h3 hm a left_mem_uIcc)
    rw [sub_self] at h
    exact h)
  have ha := hC a left_mem_uIcc
  have hb := hC b right_mem_uIcc
  change F a * G a - ∫ t in a..a, (f t * G t + F t * g t) = C at ha
  change F b * G b - ∫ t in a..b, (f t * G t + F t * g t) = C at hb
  rw [intervalIntegral.integral_same] at ha
  linear_combination ha - hb

/-! ### Basic facts on the interval -/

section Facts

variable {I : Set ℝ} (hI : OpenInterval I)

include hI in
theorem OpenInterval.closure_conn : (closure I).OrdConnected :=
  hI.conn.convex.closure.ordConnected

include hI in
theorem OpenInterval.restrict_closure :
    (volume : Measure ℝ).restrict (closure I) = volume.restrict I := by
  refine Measure.restrict_congr_set ?_
  have h := hI.conn.convex.addHaar_frontier (volume : Measure ℝ)
  have h' : ∀ᵐ x : ℝ, x ∉ frontier I := measure_eq_zero_iff_ae_notMem.1 h
  filter_upwards [h'] with x hx
  refine ⟨fun hc => ?_, fun hx => subset_closure hx⟩
  by_contra hn
  exact hx ⟨hc, fun hi => hn (interior_subset hi)⟩

include hI in
theorem OpenInterval.uIcc_subset {x y : ℝ} (hx : x ∈ closure I) (hy : y ∈ closure I) :
    uIcc x y ⊆ closure I := hI.closure_conn.uIcc_subset hx hy

include hI in
theorem OpenInterval.restrict_le {x y : ℝ} (hx : x ∈ closure I) (hy : y ∈ closure I) :
    (volume : Measure ℝ).restrict (Set.uIoc x y) ≤ volume.restrict I := by
  rw [← hI.restrict_closure]
  exact Measure.restrict_mono (uIoc_subset_uIcc.trans (hI.uIcc_subset hx hy)) le_rfl

include hI in
theorem intervalIntegrable {g : ℝ → ℂ} (hg : MemLp g 2 (volume.restrict I)) {x y : ℝ}
    (hx : x ∈ closure I) (hy : y ∈ closure I) : IntervalIntegrable g volume x y := by
  rw [intervalIntegrable_iff]
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.uIoc x y)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (measure_Ioc_lt_top :
      (volume : Measure ℝ) (Ioc (min x y) (max x y)) < ⊤)⟩
  exact (hg.mono_measure (hI.restrict_le hx hy)).integrable one_le_two

include hI in
theorem integral_congr {u v : ℝ → ℂ} (h : u =ᵐ[volume.restrict I] v) {x y : ℝ}
    (hx : x ∈ closure I) (hy : y ∈ closure I) : ∫ t in x..y, u t = ∫ t in x..y, v t := by
  have h1 : u =ᵐ[volume.restrict (Set.uIoc x y)] v := ae_mono (hI.restrict_le hx hy) h
  exact intervalIntegral.integral_congr_ae_restrict h1

theorem Prim.eq_le {F : ℝ → ℂ} {f g : L2 I} (h : Prim I F f g) {x y : ℝ} (hx : x ∈ closure I)
    (hy : y ∈ closure I) (hxy : x ≤ y) : F y - F x = ∫ t in x..y, g t := by
  rcases hxy.eq_or_lt with rfl | hlt
  · simp
  · exact h.eq x hx y hy hlt

include hI in
/-- A function whose integrals over all intervals are zero is zero almost everywhere. -/
theorem ae_zero {u : ℝ → ℂ} (hu : ∀ a ∈ I, ∀ b ∈ I, IntervalIntegrable u volume a b)
    (h0 : ∀ a ∈ I, ∀ b ∈ I, a < b → ∫ t in a..b, u t = 0) : u =ᵐ[volume.restrict I] 0 := by
  rw [Filter.EventuallyEq, ae_restrict_iff' hI.isOpen.measurableSet, ae_iff]
  refine measure_null_of_locally_null _ fun x hx => ?_
  have hxI : x ∈ I := by
    by_contra hn
    exact hx fun h => absurd h hn
  obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 (hI.isOpen.mem_nhds hxI)
  obtain ⟨a', ha', hax⟩ := exists_between hab.1
  obtain ⟨b', hxb, hb'⟩ := exists_between hab.2
  have ha : a' ∈ I := hsub ⟨ha', hax.trans hab.2⟩
  have hb : b' ∈ I := hsub ⟨hab.1.trans hxb, hb'⟩
  refine ⟨_, inter_mem_nhdsWithin _ (Ioo_mem_nhds hax hxb), ?_⟩
  have hae := (hu a' ha b' hb).ae_hasDerivAt_integral
  refine measure_mono_null ?_ (ae_iff.1 hae)
  rintro t ⟨ht, hm⟩ hd
  refine ht fun _ => ?_
  have hle : a' ≤ b' := (hax.trans hxb).le
  have h1 := hd (by rw [uIcc_of_le hle]; exact Ioo_subset_Icc_self hm) a' left_mem_uIcc
  have h2 : HasDerivAt (fun x => ∫ s in a'..x, u s) 0 t := by
    refine (hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hm.1 hm.2] with y hy
    exact h0 a' ha y (hI.conn.out ha hb (Ioo_subset_Icc_self hy)) hy.1
  exact h1.unique h2

include hI in
theorem closure_subset_closure_interior : closure I ⊆ closure (interior (closure I)) :=
  closure_mono (hI.isOpen.subset_interior_iff.2 subset_closure)

include hI in
/-- The continuous function is determined by its class. -/
theorem Prim.eqOn {F G : ℝ → ℂ} {f g g' : L2 I} (h : Prim I F f g) (h' : Prim I G f g') :
    EqOn F G (closure I) := by
  refine Measure.eqOn_of_ae_eq (μ := volume) ?_ h.cont h'.cont (closure_subset_closure_interior hI)
  rw [hI.restrict_closure]
  exact h.ae.symm.trans h'.ae

include hI in
/-- The derivative is determined by the class. -/
theorem Prim.unique {F G : ℝ → ℂ} {f g g' : L2 I} (h : Prim I F f g) (h' : Prim I G f g') :
    g = g' := by
  have i1 : ∀ (g : L2 I), ∀ a ∈ I, ∀ b ∈ I, IntervalIntegrable g volume a b := fun g a ha b hb =>
    intervalIntegrable hI (Lp.memLp g) (subset_closure ha) (subset_closure hb)
  have h0 : (fun t => g t - g' t) =ᵐ[volume.restrict I] 0 := by
    refine ae_zero hI (fun a ha b hb => (i1 g a ha b hb).sub (i1 g' a ha b hb))
      fun a ha b hb hab => ?_
    have ha' := subset_closure ha
    have hb' := subset_closure hb
    rw [intervalIntegral.integral_sub (i1 g a ha b hb) (i1 g' a ha b hb), ← h.eq a ha' b hb' hab,
      ← h'.eq a ha' b hb' hab, h.eqOn hI h' ha', h.eqOn hI h' hb', sub_self]
  refine Lp.ext ?_
  filter_upwards [h0] with t ht
  exact sub_eq_zero.1 ht

include hI in
theorem Prim.zero : Prim I (fun _ => 0) 0 0 := by
  refine ⟨continuousOn_const, Lp.coeFn_zero _ _ _, fun x hx y hy _ => ?_⟩
  rw [integral_congr hI (Lp.coeFn_zero ℂ 2 (volume.restrict I)) hx hy]
  simp

include hI in
theorem Prim.add {F G : ℝ → ℂ} {f g f' g' : L2 I} (h : Prim I F f f') (h' : Prim I G g g') :
    Prim I (fun t => F t + G t) (f + g) (f' + g') := by
  refine ⟨h.cont.add h'.cont, ?_, fun x hx y hy hxy => ?_⟩
  · filter_upwards [Lp.coeFn_add f g, h.ae, h'.ae] with t h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3]
  · have e : ∫ t in x..y, (f' + g' : L2 I) t = ∫ t in x..y, (f' t + g' t) :=
      integral_congr hI (Lp.coeFn_add f' g') hx hy
    rw [e, intervalIntegral.integral_add (intervalIntegrable hI (Lp.memLp f') hx hy)
      (intervalIntegrable hI (Lp.memLp g') hx hy), ← h.eq x hx y hy hxy, ← h'.eq x hx y hy hxy]
    ring

include hI in
theorem Prim.smul {F : ℝ → ℂ} {f f' : L2 I} (c : ℂ) (h : Prim I F f f') :
    Prim I (fun t => c * F t) (c • f) (c • f') := by
  refine ⟨continuousOn_const.mul h.cont, ?_, fun x hx y hy hxy => ?_⟩
  · filter_upwards [Lp.coeFn_smul c f, h.ae] with t h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul]
  · have e : ∫ t in x..y, (c • f' : L2 I) t = ∫ t in x..y, c * f' t :=
      integral_congr hI (Lp.coeFn_smul c f') hx hy
    rw [e, intervalIntegral.integral_const_mul, ← h.eq x hx y hy hxy]
    ring

include hI in
/-- How elements of `W(I)` are made from functions. -/
theorem Prim.of_memLp {F u : ℝ → ℂ} (hc : ContinuousOn F (closure I))
    (hF : MemLp F 2 (volume.restrict I)) (hu : MemLp u 2 (volume.restrict I))
    (h : ∀ x ∈ closure I, ∀ y ∈ closure I, x < y → F y - F x = ∫ t in x..y, u t) :
    Prim I F (hF.toLp F) (hu.toLp u) :=
  ⟨hc, hF.coeFn_toLp, fun x hx y hy hxy => (h x hx y hy hxy).trans
    (integral_congr hI hu.coeFn_toLp hx hy).symm⟩

include hI in
/-- A square-integrable function has a continuous indefinite integral on the closed interval. -/
theorem continuousOn_integral (h : L2 I) {c : ℝ} (hc : c ∈ closure I) :
    ContinuousOn (fun x => ∫ t in c..x, h t) (closure I) := by
  intro x hx
  have hsub : ∀ y ∈ closure I, uIcc c y ⊆ closure I := fun y hy => hI.uIcc_subset hc hy
  -- extend the integrand by zero
  let u : ℝ → ℂ := (closure I).indicator h
  have hu : ∀ a b : ℝ, IntervalIntegrable u volume a b := by
    intro a b
    rw [intervalIntegrable_iff]
    have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.uIoc a b)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (measure_Ioc_lt_top :
        (volume : Measure ℝ) (Ioc (min a b) (max a b)) < ⊤)⟩
    have h1 : MemLp u 2 volume := by
      rw [memLp_indicator_iff_restrict (isClosed_closure (s := I)).measurableSet.nullMeasurableSet, hI.restrict_closure]
      exact Lp.memLp h
    exact h1.restrict _ |>.integrable one_le_two
  have hcont := (intervalIntegral.continuous_primitive hu c).continuousOn (s := closure I)
  refine (hcont.congr fun y hy => ?_) x hx
  refine intervalIntegral.integral_congr fun t ht => ?_
  exact (indicator_of_mem (hsub y hy ht) _).symm

end Facts

/-! ### Boundary values -/

section Boundary

variable {I : Set ℝ} (hI : OpenInterval I)

/-- The value at the right end of the interval; the value at an infinite end is `0`. -/
def rightValue (I : Set ℝ) (Φ : ℝ → ℂ) : ℂ := open Classical in if BddAbove I then Φ (sSup I) else 0

/-- The value at the left end of the interval; the value at an infinite end is `0`. -/
def leftValue (I : Set ℝ) (Φ : ℝ → ℂ) : ℂ := open Classical in if BddBelow I then Φ (sInf I) else 0

/-- An integrable function on a half-line with a limit at infinity has the limit `0`. -/
theorem limit_eq_zero {Φ : ℝ → ℂ} {c : ℝ} {l : ℂ} (hi : IntegrableOn Φ (Ioi c))
    (hl : Tendsto Φ atTop (𝓝 l)) : l = 0 := by
  by_contra hne
  have hpos : 0 < ‖l‖ / 2 := by positivity
  have hev : ∀ᶠ x in atTop, ‖l‖ / 2 < ‖Φ x‖ :=
    hl.norm.eventually_const_lt (half_lt_self (norm_pos_iff.2 hne))
  obtain ⟨d, hd⟩ := eventually_atTop.1 hev
  have h1 : IntegrableOn Φ (Ioi (max c d)) := hi.mono_set (Ioi_subset_Ioi (le_max_left _ _))
  have h2 : IntegrableOn (fun _ : ℝ => ‖l‖ / 2) (Ioi (max c d)) := by
    refine h1.norm.mono' aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_of_nonneg hpos.le]
    exact (hd x ((le_max_right _ _).trans (le_of_lt hx))).le
  rw [integrableOn_const_iff] at h2
  simp [hpos.ne', Real.volume_Ioi] at h2

include hI in
/-- The integral of the derivative over the right part of the interval. -/
theorem integral_right {Φ φ : ℝ → ℂ} (hφ : IntegrableOn φ I) (hΦ : IntegrableOn Φ I)
    (h : ∀ x ∈ closure I, ∀ y ∈ closure I, x ≤ y → Φ y - Φ x = ∫ t in x..y, φ t) {c : ℝ}
    (hc : c ∈ I) : ∫ t in I ∩ Ioi c, φ t = rightValue I Φ - Φ c := by
  unfold rightValue
  split_ifs with hb
  · have hs : I ∩ Ioi c = Ioo c (sSup I) := by
      ext x
      constructor
      · rintro ⟨hx, hcx⟩
        refine ⟨hcx, lt_of_le_of_ne (le_csSup hb hx) ?_⟩
        rintro rfl
        obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 (hI.isOpen.mem_nhds hx)
        obtain ⟨y, hy, hy'⟩ := exists_between hab.2
        exact absurd (le_csSup hb (hsub ⟨hab.1.trans hy, hy'⟩)) (not_le.2 hy)
      · rintro ⟨hcx, hx⟩
        obtain ⟨y, hy, hxy⟩ := exists_lt_of_lt_csSup hI.nonempty hx
        exact ⟨hI.conn.out hc hy ⟨hcx.le, hxy.le⟩, hcx⟩
    have hle : c ≤ sSup I := le_csSup hb hc
    rw [hs, h c (subset_closure hc) _ (csSup_mem_closure hI.nonempty hb) hle,
      intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo]
  · have hs : I ∩ Ioi c = Ioi c := by
      refine inter_eq_right.2 fun x hx => ?_
      obtain ⟨y, hy, hxy⟩ := not_bddAbove_iff.1 hb x
      exact hI.conn.out hc hy ⟨le_of_lt hx, hxy.le⟩
    have hsub : Ioi c ⊆ I := inter_eq_right.1 hs
    rw [hs]
    have h1 := intervalIntegral_tendsto_integral_Ioi c (hφ.mono_set hsub) tendsto_id
    have h2 : Tendsto Φ atTop (𝓝 (Φ c + ∫ t in Ioi c, φ t)) := by
      refine (h1.const_add (Φ c)).congr' ?_
      filter_upwards [eventually_gt_atTop c] with y hy
      rw [id, ← h c (subset_closure hc) y (subset_closure (hsub hy)) (le_of_lt hy)]
      ring
    have h3 := limit_eq_zero (hΦ.mono_set hsub) h2
    linear_combination h3

/-- The reflected interval. -/
theorem OpenInterval.neg (hI : OpenInterval I) : OpenInterval (-I) := by
  refine ⟨hI.isOpen.neg, ⟨fun x hx y hy z hz => ?_⟩, hI.nonempty.neg⟩
  exact hI.conn.out (Set.mem_neg.1 hy) (Set.mem_neg.1 hx) ⟨neg_le_neg hz.2, neg_le_neg hz.1⟩

include hI in
/-- The integral of the derivative over the left part, by reflection. -/
theorem integral_left {Φ φ : ℝ → ℂ} (hφ : IntegrableOn φ I) (hΦ : IntegrableOn Φ I)
    (h : ∀ x ∈ closure I, ∀ y ∈ closure I, x ≤ y → Φ y - Φ x = ∫ t in x..y, φ t) {c : ℝ}
    (hc : c ∈ I) : ∫ t in I ∩ Iio c, φ t = Φ c - leftValue I Φ := by
  have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
  have hem : MeasurableEmbedding (Neg.neg : ℝ → ℝ) := (MeasurableEquiv.neg ℝ).measurableEmbedding
  have i1 : IntegrableOn (fun t => -φ (-t)) (-I) :=
    ((hmp.integrableOn_comp_preimage hem).2 hφ).neg
  have i2 : IntegrableOn (fun t => Φ (-t)) (-I) := (hmp.integrableOn_comp_preimage hem).2 hΦ
  have key := integral_right hI.neg i1 i2 (c := -c) (by
    intro x hx y hy hxy
    rw [← neg_closure] at hx hy
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_neg (fun t => φ t),
      ← h _ hy _ hx (neg_le_neg hxy)]
    ring) (by simpa using hc)
  have hs : -I ∩ Ioi (-c) = Neg.neg ⁻¹' (I ∩ Iio c) := by
    ext x
    simp
  have hv : rightValue (-I) (fun t => Φ (-t)) = leftValue I Φ := by
    have hb' : BddAbove (-I) ↔ BddBelow I := bddAbove_neg
    by_cases hb : BddBelow I <;> simp [rightValue, leftValue, hb, hb', Real.sSup_neg]
  rw [hv, hs, integral_neg, hmp.setIntegral_preimage_emb hem φ, neg_neg] at key
  linear_combination -key

include hI in
/-- The integral of the derivative over the whole interval is the difference of the values at the
two ends. -/
theorem integral_eq {Φ φ : ℝ → ℂ} (hφ : IntegrableOn φ I) (hΦ : IntegrableOn Φ I)
    (h : ∀ x ∈ closure I, ∀ y ∈ closure I, x ≤ y → Φ y - Φ x = ∫ t in x..y, φ t) :
    ∫ t in I, φ t = rightValue I Φ - leftValue I Φ := by
  obtain ⟨c, hc⟩ := hI.nonempty
  have hs : I =ᵐ[volume] (I ∩ Iio c ∪ I ∩ Ioi c : Set ℝ) := by
    have hne : ∀ᵐ x : ℝ, x ≠ c := by simp [ae_iff, measure_singleton]
    filter_upwards [hne] with x hx
    refine ⟨fun hi => ?_, fun hi => hi.elim And.left And.left⟩
    exact (lt_or_gt_of_ne hx).imp (fun h => ⟨hi, h⟩) fun h => ⟨hi, h⟩
  have hd : Disjoint (I ∩ Iio c) (I ∩ Ioi c) :=
    disjoint_left.2 fun x h1 h2 => lt_asymm (mem_Iio.1 h1.2) (mem_Ioi.1 h2.2)
  rw [setIntegral_congr_set hs, setIntegral_union hd (hI.isOpen.measurableSet.inter measurableSet_Ioi)
    (hφ.mono_set inter_subset_left) (hφ.mono_set inter_subset_left),
    integral_left hI hφ hΦ h hc, integral_right hI hφ hΦ h hc]
  ring

include hI in
/-- Integration by parts between two points of the closed interval. -/
theorem Prim.parts {F G : ℝ → ℂ} {f f' g g' : L2 I} (hF : Prim I F f f') (hG : Prim I G g g')
    {x y : ℝ} (hx : x ∈ closure I) (hy : y ∈ closure I) (hxy : x ≤ y) :
    conj (F y) * G y - conj (F x) * G x = ∫ t in x..y, (conj (f' t) * G t + conj (F t) * g' t) := by
  have hsub : Icc x y ⊆ closure I := hI.closure_conn.out hx hy
  have i1 := intervalIntegrable hI (Lp.memLp f') hx hy
  refine (Interval.parts hxy (F := fun t => conj (F t)) (f := fun t => conj (f' t)) ?_
    (intervalIntegrable hI (Lp.memLp g') hx hy) (fun t ht => ?_) fun t ht => ?_).symm
  · exact ⟨Complex.conjCLE.toContinuousLinearMap.integrable_comp i1.1,
      Complex.conjCLE.toContinuousLinearMap.integrable_comp i1.2⟩
  · rw [intervalIntegral.intervalIntegral_conj, ← hF.eq_le hx (hsub ht) ht.1, map_sub]
  · exact hG.eq_le hx (hsub ht) ht.1

include hI in
/-- **Integration by parts on the whole interval**: `⟪f', g⟫ + ⟪f, g'⟫` is the difference of the
values of `conj F * G` at the two ends, where the value at an infinite end is `0`. -/
theorem Prim.boundary {F G : ℝ → ℂ} {f f' g g' : L2 I} (hF : Prim I F f f') (hG : Prim I G g g') :
    ⟪f', g⟫ + ⟪f, g'⟫ = rightValue I (fun t => conj (F t) * G t) -
      leftValue I (fun t => conj (F t) * G t) := by
  have e1 : (fun t => ⟪f' t, g t⟫) =ᵐ[volume.restrict I] fun t => conj (f' t) * G t := by
    filter_upwards [hG.ae] with t ht
    rw [ht, RCLike.inner_apply, mul_comm]
  have e2 : (fun t => ⟪f t, g' t⟫) =ᵐ[volume.restrict I] fun t => conj (F t) * g' t := by
    filter_upwards [hF.ae] with t ht
    rw [ht, RCLike.inner_apply, mul_comm]
  have e3 : (fun t => ⟪f t, g t⟫) =ᵐ[volume.restrict I] fun t => conj (F t) * G t := by
    filter_upwards [hF.ae, hG.ae] with t ht ht'
    rw [ht, ht', RCLike.inner_apply, mul_comm]
  have i1 := (L2.integrable_inner (𝕜 := ℂ) f' g).congr e1
  have i2 := (L2.integrable_inner (𝕜 := ℂ) f g').congr e2
  have i3 := (L2.integrable_inner (𝕜 := ℂ) f g).congr e3
  rw [L2.inner_def, L2.inner_def, integral_congr_ae e1, integral_congr_ae e2, ← integral_add i1 i2]
  exact integral_eq hI (i1.add i2) i3 fun x hx y hy hxy => hF.parts hI hG hx hy hxy

end Boundary

/-! ### The unit interval -/

section Unit

theorem openInterval_unit : OpenInterval (Ioo (0 : ℝ) 1) :=
  ⟨isOpen_Ioo, ordConnected_Ioo, nonempty_Ioo.2 zero_lt_one⟩

theorem closure_unit : closure (Ioo (0 : ℝ) 1) = Icc 0 1 := closure_Ioo zero_ne_one

theorem frontier_unit : frontier (Ioo (0 : ℝ) 1) = {0, 1} := frontier_Ioo zero_lt_one

/-- Integration by parts on `W(0,1)`. -/
theorem boundary_unit {F G : ℝ → ℂ} {f f' g g' : L2 (Ioo (0 : ℝ) 1)}
    (hF : Prim (Ioo 0 1) F f f') (hG : Prim (Ioo 0 1) G g g') :
    ⟪f', g⟫ + ⟪f, g'⟫ = conj (F 1) * G 1 - conj (F 0) * G 0 := by
  rw [hF.boundary openInterval_unit hG, rightValue, leftValue, ite_eq_left bddAbove_Ioo,
    ite_eq_left bddBelow_Ioo, csSup_Ioo zero_lt_one, csInf_Ioo zero_lt_one]

/-- A continuously differentiable function gives an element of `W(0,1)`. -/
theorem prim_of_hasDerivAt {F F' : ℝ → ℂ} (h : ∀ x, HasDerivAt F (F' x) x) (h' : Continuous F') :
    ∃ f f' : L2 (Ioo (0 : ℝ) 1), Prim (Ioo 0 1) F f f' ∧ f' =ᵐ[volume.restrict (Ioo 0 1)] F' := by
  have hc : Continuous F := continuous_iff_continuousAt.2 fun x => (h x).continuousAt
  have mem : ∀ {u : ℝ → ℂ}, Continuous u → MemLp u 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
    intro u hu
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hu.continuousOn
    refine MemLp.of_bound hu.aestronglyMeasurable C ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact hC x (Ioo_subset_Icc_self hx)
  refine ⟨(mem hc).toLp F, (mem h').toLp F', ?_, (mem h').coeFn_toLp⟩
  refine Prim.of_memLp openInterval_unit hc.continuousOn (mem hc) (mem h') fun x _ y _ _ => ?_
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t)
    (h'.intervalIntegrable x y)).symm

end Unit

end Arche.Lessons.Unbounded.Interval
