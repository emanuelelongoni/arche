import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic
import Arche.Lessons.InequalitiesTwo.Hoelder

noncomputable section
namespace Arche.Lessons.InequalitiesTwo.Opial
open MeasureTheory Set Filter Topology

variable {g G : ℝ → ℝ} {a h : ℝ}

/-- Step 1. The integral over a triangle is half of the integral over the square. -/
lemma triangle (ha : 0 ≤ a) (hG : IntervalIntegrable G volume 0 a) :
    ∫ x in 0..a, (∫ t in 0..x, G t) * G x = (∫ t in 0..a, G t) ^ 2 / 2 := by
  let μ := volume.restrict (Ioc 0 a)
  have iG : Integrable G μ := (intervalIntegrable_iff_integrableOn_Ioc_of_le ha).mp hG
  let H : ℝ × ℝ → ℝ := fun p => G p.1 * G p.2
  have iH : Integrable H (μ.prod μ) := iG.mul_prod iG
  let T : Set (ℝ × ℝ) := {p | p.1 < p.2}
  let T' : Set (ℝ × ℝ) := {p | p.2 < p.1}
  have mT : MeasurableSet T := measurableSet_lt measurable_fst measurable_snd
  have mT' : MeasurableSet T' := measurableSet_lt measurable_snd measurable_fst
  -- the triangle `t < x`, by Fubini
  have one : ∫ p, T.indicator H p ∂μ.prod μ = ∫ x in 0..a, (∫ t in 0..x, G t) * G x := by
    rw [integral_prod_symm _ (iH.indicator mT), intervalIntegral.integral_of_le ha]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    have e : (fun t => T.indicator H (t, x)) = (Iio x).indicator fun t => G t * G x := by
      funext t
      simp [indicator, T, H]
    simp only [e]
    rw [integral_indicator measurableSet_Iio, integral_mul_const,
      intervalIntegral.integral_of_le hx.1.le, integral_Ioc_eq_integral_Ioo,
      Measure.restrict_restrict measurableSet_Iio]
    congr 3
    ext t
    exact ⟨fun k => ⟨k.2.1, k.1⟩, fun k => ⟨k.2, k.1, (mem_Iio.mp k.2).le.trans hx.2⟩⟩
  -- the other triangle, by symmetry
  have two : ∫ p, T'.indicator H p ∂μ.prod μ = ∫ p, T.indicator H p ∂μ.prod μ := by
    rw [← integral_prod_swap]
    refine integral_congr_ae (.of_forall fun p => ?_)
    simp only [indicator, T, T', H, mem_ofPred_eq, Prod.fst_swap, Prod.snd_swap]
    split_ifs
    · ring
    · rfl
  -- the diagonal has measure zero
  have diagonal : ∀ᵐ p ∂μ.prod μ, p.1 ≠ p.2 := by
    have m : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
      measurableSet_eq_fun measurable_fst measurable_snd
    have z : μ.prod μ {p | p.1 = p.2} = 0 := by
      refine (Measure.measure_prod_null m).mpr (.of_forall fun x => ?_)
      have e : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by
        ext t; simp [eq_comm]
      simp [e]
    simpa [ae_iff] using z
  have whole : (∫ t in 0..a, G t) ^ 2 =
      (∫ p, T.indicator H p ∂μ.prod μ) + ∫ p, T'.indicator H p ∂μ.prod μ := by
    rw [← integral_add (iH.indicator mT) (iH.indicator mT'), sq,
      intervalIntegral.integral_of_le ha, ← integral_prod_mul]
    refine integral_congr_ae ?_
    filter_upwards [diagonal] with p hp
    rcases lt_or_gt_of_ne hp with l | l
    · simp [indicator, T, T', H, l, l.not_gt]
    · simp [indicator, T, T', H, l, l.not_gt]
  rw [two, one] at whole
  linarith

/-- The hypotheses on an interval from `0` to `a`. -/
structure Good (g : ℝ → ℝ) (a : ℝ) : Prop where
  pos : 0 < a
  int : IntervalIntegrable g volume 0 a
  sq : IntervalIntegrable (fun x => g x ^ 2) volume 0 a

/-- A measurable square integrable function on `[0, h]` is integrable. -/
lemma good (hh : 0 < h) (mg : AEMeasurable g (volume.restrict (Icc 0 h)))
    (sg : IntegrableOn (fun x => g x ^ 2) (Icc 0 h)) : Good g h := by
  have H := Hoelder.hoelder (p := 2) (q := 2) (f := fun x => |g x|) (g := fun _ => (1 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) mg.abs aemeasurable_const
    (.of_forall fun x => abs_nonneg _) (.of_forall fun _ => zero_le_one)
    (by simpa [IntegrableOn] using sg) (by simp)
  have ig : IntegrableOn g (Icc 0 h) :=
    (integrable_norm_iff mg.aestronglyMeasurable).mp (by simpa using H.1)
  exact ⟨hh, (intervalIntegrable_iff_integrableOn_Icc_of_le hh.le).mpr ig,
    (intervalIntegrable_iff_integrableOn_Icc_of_le hh.le).mpr sg⟩

/-- The Cauchy-Schwarz step: Hölder's inequality for `|g|` and `1` with `p = q = 2`. -/
lemma cauchy (k : Good g a) :
    (∫ x in 0..a, |g x|) ^ 2 ≤ a * ∫ x in 0..a, g x ^ 2 ∧
    ((∫ x in 0..a, |g x|) ^ 2 = a * ∫ x in 0..a, g x ^ 2 →
      ∃ c, 0 ≤ c ∧ ∀ᵐ x ∂volume.restrict (Ioc 0 a), |g x| = c) := by
  let μ := volume.restrict (Ioc 0 a)
  have ig : Integrable g μ := (intervalIntegrable_iff_integrableOn_Ioc_of_le k.pos.le).mp k.int
  have sg : Integrable (fun x => g x ^ 2) μ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le k.pos.le).mp k.sq
  obtain ⟨-, le, iff⟩ := Hoelder.hoelder (μ := μ) (p := 2) (q := 2) (f := fun x => |g x|)
    (g := fun _ => (1 : ℝ)) (by norm_num) (by norm_num) (by norm_num) ig.aemeasurable.abs
    aemeasurable_const (.of_forall fun x => abs_nonneg _) (.of_forall fun _ => zero_le_one)
    (by simpa using sg) (by simp)
  have one : ∫ _x, (1 : ℝ) ∂μ = a := by simp [μ, k.pos.le]
  simp only [mul_one, Real.rpow_two, sq_abs, one_pow, one, ← Real.sqrt_eq_rpow] at le iff
  rw [intervalIntegral.integral_of_le k.pos.le, intervalIntegral.integral_of_le k.pos.le]
  change (∫ x, |g x| ∂μ) ^ 2 ≤ a * ∫ x, g x ^ 2 ∂μ ∧ ((∫ x, |g x| ∂μ) ^ 2 = a * ∫ x, g x ^ 2 ∂μ → _)
  have Y0 : 0 ≤ ∫ x, |g x| ∂μ := integral_nonneg fun _ => abs_nonneg _
  have S0 : 0 ≤ ∫ x, g x ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have R : (√(∫ x, g x ^ 2 ∂μ) * √a) ^ 2 = a * ∫ x, g x ^ 2 ∂μ := by
    rw [mul_pow, Real.sq_sqrt S0, Real.sq_sqrt k.pos.le, mul_comm]
  refine ⟨R ▸ pow_le_pow_left₀ Y0 le 2, fun e => ?_⟩
  obtain ⟨α, β, α0, β0, ne, ae⟩ := iff.mp
    ((pow_left_inj₀ Y0 (by positivity) two_ne_zero).mp (e.trans R.symm))
  have αp : α ≠ 0 := by
    rintro rfl
    have : NeZero μ := ⟨by simp [μ, k.pos]⟩
    obtain ⟨x, hx⟩ := ae.exists
    exact ne ⟨rfl, by simpa using hx.symm⟩
  refine ⟨√(β / α), Real.sqrt_nonneg _, ?_⟩
  filter_upwards [ae] with x hx
  rw [← Real.sqrt_sq_eq_abs]
  congr 1
  field_simp
  linarith

/-- The primitive is at most the variation `y`. -/
lemma below {x : ℝ} (hx : 0 ≤ x) : |∫ t in 0..x, g t| ≤ ∫ t in 0..x, |g t| :=
  intervalIntegral.abs_integral_le_integral_abs hx

lemma primitive (k : Good g a) : ContinuousOn (fun x => ∫ t in 0..x, g t) (Icc 0 a) ∧
    ContinuousOn (fun x => ∫ t in 0..x, |g t|) (Icc 0 a) := by
  rw [← uIcc_of_le k.pos.le]
  exact ⟨intervalIntegral.continuousOn_primitive_interval' k.int left_mem_uIcc,
    intervalIntegral.continuousOn_primitive_interval' k.int.abs left_mem_uIcc⟩

lemma integrableTerms (k : Good g a) :
    IntervalIntegrable (fun x => |(∫ t in 0..x, g t) * g x|) volume 0 a ∧
    IntervalIntegrable (fun x => (∫ t in 0..x, |g t|) * |g x|) volume 0 a := by
  obtain ⟨c1, c2⟩ := primitive k
  rw [← uIcc_of_le k.pos.le] at c1 c2
  exact ⟨(k.int.continuousOn_mul c1).abs, k.int.abs.continuousOn_mul c2⟩

/-- Step 2. The two inequalities with one zero. -/
lemma oneEnd (k : Good g a) :
    ∫ x in 0..a, |(∫ t in 0..x, g t) * g x| ≤ (∫ x in 0..a, |g x|) ^ 2 / 2 ∧
    (∫ x in 0..a, |g x|) ^ 2 / 2 ≤ a / 2 * ∫ x in 0..a, g x ^ 2 := by
  obtain ⟨i1, i2⟩ := integrableTerms k
  constructor
  · rw [← triangle k.pos.le k.int.abs]
    refine intervalIntegral.integral_mono_on k.pos.le i1 i2 fun x hx => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (below hx.1) (abs_nonneg _)
  · linarith [(cauchy k).1]

/-- The first half of step 4: equality with one zero forces a linear function. -/
lemma linearOfEquality (k : Good g a)
    (e : ∫ x in 0..a, |(∫ t in 0..x, g t) * g x| = a / 2 * ∫ x in 0..a, g x ^ 2) :
    ∃ c, ∀ x ∈ Icc 0 a, ∫ t in 0..x, g t = c * x := by
  obtain ⟨l1, l2⟩ := oneEnd k
  obtain ⟨i1, i2⟩ := integrableTerms k
  obtain ⟨c1, c10, hc1⟩ := (cauchy k).2 (by linarith)
  -- it is enough that `g` is almost everywhere constant
  suffices ∃ c, ∀ᵐ x ∂volume.restrict (Ioc 0 a), g x = c by
    obtain ⟨c, hc⟩ := this
    refine ⟨c, fun x hx => ?_⟩
    have : ∫ t in 0..x, g t = ∫ _t in 0..x, c := by
      rw [intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le hx.1]
      exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hx.2) hc)
    rw [this]
    simp [mul_comm]
  rcases c10.eq_or_lt with rfl | c1p
  · exact ⟨0, by filter_upwards [hc1] with x hx using abs_eq_zero.mp hx⟩
  -- the integral of `(y - |f|)|g|` is zero, so `|f| = y`
  have zero : ∫ x in 0..a, ((∫ t in 0..x, |g t|) * |g x| - |(∫ t in 0..x, g t) * g x|) = 0 := by
    rw [intervalIntegral.integral_sub i2 i1, triangle k.pos.le k.int.abs]
    linarith
  rw [intervalIntegral.integral_of_le k.pos.le] at zero
  have nn : 0 ≤ᵐ[volume.restrict (Ioc 0 a)]
      fun x => (∫ t in 0..x, |g t|) * |g x| - |(∫ t in 0..x, g t) * g x| := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    simp only [Pi.zero_apply]
    rw [abs_mul, sub_nonneg]
    exact mul_le_mul_of_nonneg_right (below hx.1.le) (abs_nonneg _)
  have ae := (integral_eq_zero_iff_of_nonneg_ae nn
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le k.pos.le).mp (i2.sub i1))).mp zero
  have same : (fun x => |∫ t in 0..x, g t|) =ᵐ[volume.restrict (Ioc 0 a)]
      fun x => ∫ t in 0..x, |g t| := by
    filter_upwards [ae, hc1] with x hx hg
    simp only [Pi.zero_apply] at hx
    rw [abs_mul, hg, ← sub_mul] at hx
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_right c1p.ne')).symm
  -- by continuity also at the end `a`
  obtain ⟨cf, cy⟩ := primitive k
  have atEnd := Measure.eqOn_Ioc_of_ae_eq volume same (cf.abs.mono Ioc_subset_Icc_self)
    (cy.mono Ioc_subset_Icc_self) (right_mem_Ioc.mpr k.pos)
  simp only at atEnd
  have ig := (intervalIntegrable_iff_integrableOn_Ioc_of_le k.pos.le).mp k.int
  -- so `g` has one sign
  rcases le_total 0 (∫ t in 0..a, g t) with s | s
  · rw [abs_of_nonneg s] at atEnd
    have z : ∫ t in Ioc 0 a, (|g t| - g t) = 0 := by
      rw [integral_sub ig.abs ig, ← intervalIntegral.integral_of_le k.pos.le,
        ← intervalIntegral.integral_of_le k.pos.le, atEnd, sub_self]
    have one := (integral_eq_zero_iff_of_nonneg
      (fun t => sub_nonneg.mpr (le_abs_self (g t))) (ig.abs.sub ig)).mp z
    refine ⟨c1, ?_⟩
    filter_upwards [one, hc1] with x hx hg
    simp only [Pi.zero_apply] at hx
    linarith
  · rw [abs_of_nonpos s] at atEnd
    have z : ∫ t in Ioc 0 a, (|g t| + g t) = 0 := by
      rw [integral_add ig.abs ig, ← intervalIntegral.integral_of_le k.pos.le,
        ← intervalIntegral.integral_of_le k.pos.le, ← atEnd, neg_add_cancel]
    have one := (integral_eq_zero_iff_of_nonneg
      (f := fun t => |g t| + g t) (fun t => by
        simpa [add_comm] using neg_le_iff_add_nonneg.mp (neg_abs_le (g t)))
      (ig.abs.add ig)).mp z
    refine ⟨-c1, ?_⟩
    filter_upwards [one, hc1] with x hx hg
    simp only [Pi.zero_apply] at hx
    linarith

/-- The second half of step 4: for a linear function `|g|` is almost everywhere constant, and
both sides are equal. -/
lemma equalityOfLinear (k : Good g a) {c : ℝ} (hc : ∀ x ∈ Icc 0 a, ∫ t in 0..x, g t = c * x) :
    ∫ x in 0..a, |(∫ t in 0..x, g t) * g x| = a / 2 * ∫ x in 0..a, g x ^ 2 := by
  have ae : ∀ᵐ x ∂volume.restrict (Ioo 0 a), g x = c := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [k.int.ae_hasDerivAt_integral] with x hx mem
    have m := uIcc_of_le k.pos.le ▸ Ioo_subset_Icc_self mem
    have d := hx m 0 left_mem_uIcc
    have l : HasDerivAt (fun x => ∫ t in 0..x, g t) c x := by
      refine HasDerivAt.congr_of_eventuallyEq (f := fun x => c * x)
        (by simpa using! (hasDerivAt_id' x).const_mul c) ?_
      filter_upwards [Ioo_mem_nhds mem.1 mem.2] with y hy using hc y (Ioo_subset_Icc_self hy)
    exact d.unique l
  rw [intervalIntegral.integral_of_le k.pos.le, intervalIntegral.integral_of_le k.pos.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  have e1 : ∫ x in Ioo 0 a, |(∫ t in 0..x, g t) * g x| = ∫ x in Ioo 0 a, c ^ 2 * x := by
    refine integral_congr_ae ?_
    filter_upwards [ae, ae_restrict_mem measurableSet_Ioo] with x hx mem
    rw [hc x (Ioo_subset_Icc_self mem), hx, show c * x * c = c ^ 2 * x by ring,
      abs_of_nonneg (mul_nonneg (sq_nonneg _) mem.1.le)]
  have e2 : ∫ x in Ioo 0 a, g x ^ 2 = ∫ _x in Ioo 0 a, c ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [ae] with x hx
    rw [hx]
  rw [e1, e2, ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le k.pos.le, ← intervalIntegral.integral_of_le k.pos.le, intervalIntegral.integral_const_mul,
    integral_id]
  simp
  ring

/-- The reflected function `x ↦ -g(h - x)` on the half interval. -/
lemma reflected (k : Good g h) : Good (fun x => -g (h - x)) (h / 2) := by
  have sub : uIcc 0 (h / 2) ⊆ uIcc 0 h := by
    rw [uIcc_of_le k.pos.le, uIcc_of_le (by linarith [k.pos])]
    exact Icc_subset_Icc_right (by linarith [k.pos])
  have r1 := (k.int.comp_sub_left h).symm
  have r2 := (k.sq.comp_sub_left h).symm
  simp only [sub_self, sub_zero] at r1 r2
  exact ⟨by linarith [k.pos], (r1.mono_set sub).neg, by simpa using r2.mono_set sub⟩

lemma firstHalf (k : Good g h) : Good g (h / 2) := by
  have sub : uIcc 0 (h / 2) ⊆ uIcc 0 h := by
    rw [uIcc_of_le k.pos.le, uIcc_of_le (by linarith [k.pos])]
    exact Icc_subset_Icc_right (by linarith [k.pos])
  exact ⟨by linarith [k.pos], k.int.mono_set sub, k.sq.mono_set sub⟩

/-- If `f(h) = 0`, the primitive of the reflected function is the reflected primitive. -/
lemma reflectedPrimitive (k : Good g h) (z : ∫ t in 0..h, g t = 0) {x : ℝ} (hx : x ∈ Icc 0 h) :
    ∫ t in 0..x, -g (h - t) = ∫ t in 0..h - x, g t := by
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_sub_left (fun t => g t),
    sub_zero]
  have m : h - x ∈ uIcc 0 h := by
    rw [uIcc_of_le k.pos.le]; exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have := intervalIntegral.integral_add_adjacent_intervals
    (k.int.mono_set (uIcc_subset_uIcc_left m)) (k.int.mono_set (uIcc_subset_uIcc_right m))
  linarith

/-- Both integrals are the sums of the integrals for `g` and for the reflected function. -/
lemma halves (k : Good g h) (z : ∫ t in 0..h, g t = 0) :
    ∫ x in 0..h, |(∫ t in 0..x, g t) * g x| =
      (∫ x in 0..h / 2, |(∫ t in 0..x, g t) * g x|) +
      ∫ x in 0..h / 2, |(∫ t in 0..x, -g (h - t)) * -g (h - x)| ∧
    ∫ x in 0..h, g x ^ 2 = (∫ x in 0..h / 2, g x ^ 2) + ∫ x in 0..h / 2, (-g (h - x)) ^ 2 := by
  have h0 := k.pos
  have m : h / 2 ∈ uIcc 0 h := by
    rw [uIcc_of_le h0.le]; exact ⟨by linarith, by linarith⟩
  have cut {F : ℝ → ℝ} (iF : IntervalIntegrable F volume 0 h) :
      ∫ x in 0..h, F x = (∫ x in 0..h / 2, F x) + ∫ x in 0..h / 2, F (h - x) := by
    rw [intervalIntegral.integral_comp_sub_left F, sub_zero, show h - h / 2 = h / 2 by ring]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (iF.mono_set (uIcc_subset_uIcc_left m)) (iF.mono_set (uIcc_subset_uIcc_right m))).symm
  constructor
  · rw [cut (integrableTerms k).1]
    congr 1
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (by linarith)] at hx
    rw [reflectedPrimitive k z ⟨hx.1, by linarith [hx.2]⟩, mul_neg, abs_neg]
  · rw [cut k.sq]
    simp

/-- ana.inequalities-two.opial.proof. The integral on the left exists; part (a); part (b); and the
two directions of the case of equality. -/
theorem opial (hh : 0 < h) (mg : AEMeasurable g (volume.restrict (Icc 0 h)))
    (sg : IntegrableOn (fun x => g x ^ 2) (Icc 0 h)) :
    let f := fun x => ∫ t in 0..x, g t
    IntervalIntegrable g volume 0 h ∧
    IntervalIntegrable (fun x => |f x * g x|) volume 0 h ∧
    ∫ x in 0..h, |f x * g x| ≤ h / 2 * ∫ x in 0..h, g x ^ 2 ∧
    (f h = 0 →
      ∫ x in 0..h, |f x * g x| ≤ h / 4 * ∫ x in 0..h, g x ^ 2 ∧
      (∫ x in 0..h, |f x * g x| = h / 4 * ∫ x in 0..h, g x ^ 2 ↔
        ∃ c : ℝ, ∀ x ∈ Icc 0 h, f x = c * min x (h - x))) := by
  intro f
  have k := good hh mg sg
  refine ⟨k.int, (integrableTerms k).1, (oneEnd k).1.trans (oneEnd k).2, fun z => ?_⟩
  -- Step 3. The second step for `g` and for the reflected function.
  have k1 := firstHalf k
  have k2 := reflected k
  obtain ⟨e1, e2⟩ := halves k z
  have l1 := (oneEnd k1).1.trans (oneEnd k1).2
  have l2 := (oneEnd k2).1.trans (oneEnd k2).2
  change ∫ x in 0..h, |(∫ t in 0..x, g t) * g x| ≤ _ ∧
    (∫ x in 0..h, |(∫ t in 0..x, g t) * g x| = _ ↔ _)
  rw [e1, e2, mul_add]
  rw [show h / 2 / 2 = h / 4 by ring] at l1 l2
  refine ⟨add_le_add l1 l2, fun e => ?_, ?_⟩
  · -- Step 4. Both inequalities are equations, so `f` is linear on both halves.
    obtain ⟨c, hc⟩ := linearOfEquality k1 (by rw [show h / 2 / 2 = h / 4 by ring]; linarith)
    obtain ⟨c', hc'⟩ := linearOfEquality k2 (by rw [show h / 2 / 2 = h / 4 by ring]; linarith)
    have right (x) (hx : x ∈ Icc 0 (h / 2)) : f (h - x) = c' * x := by
      rw [← hc' x hx]
      exact (reflectedPrimitive k z ⟨hx.1, by linarith [hx.2]⟩).symm
    have mid : h / 2 ∈ Icc 0 (h / 2) := ⟨by linarith, le_rfl⟩
    have same : c = c' := by
      have a := hc _ mid
      have b := right _ mid
      rw [show h - h / 2 = h / 2 by ring] at b
      exact mul_right_cancel₀ (show h / 2 ≠ 0 by positivity) (a.symm.trans b)
    refine ⟨c, fun x hx => ?_⟩
    rcases le_total x (h / 2) with l | l
    · rw [min_eq_left (by linarith)]
      exact hc x ⟨hx.1, l⟩
    · rw [min_eq_right (by linarith), same, ← right (h - x) ⟨by linarith [hx.2], by linarith⟩]
      congr 1
      ring
  · rintro ⟨c, hc⟩
    have a := equalityOfLinear k1 (c := c) fun x hx => by
      have := hc x ⟨hx.1, by linarith [hx.2]⟩
      rwa [min_eq_left (by linarith [hx.2])] at this
    have b := equalityOfLinear k2 (c := c) fun x hx => by
      rw [reflectedPrimitive k z ⟨hx.1, by linarith [hx.2]⟩]
      have := hc (h - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
      rwa [min_eq_right (by linarith [hx.2]), sub_sub_cancel] at this
    rw [a, b]
    ring

/-- The last remark of the statement: for a function with a continuous derivative that is zero at
both ends, equality holds only for the zero function. -/
theorem continuousDerivative {f f' : ℝ → ℝ} (hh : 0 < h)
    (d : ∀ x ∈ Icc 0 h, HasDerivWithinAt f (f' x) (Icc 0 h) x)
    (cf : ContinuousOn f' (Icc 0 h)) (f0 : f 0 = 0) (fh : f h = 0) :
    ∫ x in 0..h, |f x * f' x| ≤ h / 4 * ∫ x in 0..h, f' x ^ 2 ∧
    (∫ x in 0..h, |f x * f' x| = h / 4 * ∫ x in 0..h, f' x ^ 2 ↔ ∀ x ∈ Icc 0 h, f x = 0) := by
  have prim (x) (hx : x ∈ Icc 0 h) : ∫ t in 0..x, f' t = f x := by
    have sub : Icc 0 x ⊆ Icc 0 h := Icc_subset_Icc_right hx.2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
      (fun t ht => ((d t (sub ht)).continuousWithinAt).mono sub)
      (fun t ht => (d t (sub (Ioo_subset_Icc_self ht))).hasDerivAt
        (Icc_mem_nhds ht.1 (ht.2.trans_le hx.2)))
      ((cf.mono sub).intervalIntegrable_of_Icc hx.1), f0, sub_zero]
  obtain ⟨-, -, -, O⟩ := opial (g := f') hh (cf.aemeasurable measurableSet_Icc)
    ((cf.pow 2).integrableOn_compact isCompact_Icc)
  obtain ⟨le, iff⟩ := O ((prim h ⟨hh.le, le_rfl⟩).trans fh)
  have e : ∫ x in 0..h, |(∫ t in 0..x, f' t) * f' x| = ∫ x in 0..h, |f x * f' x| := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [prim x (uIcc_of_le hh.le ▸ hx)]
  simp only [e] at le iff
  refine ⟨le, iff.trans ⟨fun ⟨c, hc⟩ => ?_, fun z => ⟨0, fun x hx => ?_⟩⟩⟩
  · -- the graph has a corner at `h / 2`
    have mid : h / 2 ∈ Icc 0 h := ⟨by linarith, by linarith⟩
    have D := (d _ mid).hasDerivAt (Icc_mem_nhds (by linarith) (by linarith))
    have m1 : h / 2 ∈ Icc 0 (h / 2) := ⟨by linarith, le_rfl⟩
    have m2 : h / 2 ∈ Icc (h / 2) h := ⟨le_rfl, by linarith⟩
    have v1 (x) (hx : x ∈ Icc 0 (h / 2)) : f x = c * x := by
      have := hc x ⟨hx.1, by linarith [hx.2]⟩
      rwa [prim x ⟨hx.1, by linarith [hx.2]⟩, min_eq_left (by linarith [hx.2])] at this
    have v2 (x) (hx : x ∈ Icc (h / 2) h) : f x = c * (h - x) := by
      have := hc x ⟨by linarith [hx.1], hx.2⟩
      rwa [prim x ⟨by linarith [hx.1], hx.2⟩, min_eq_right (by linarith [hx.1])] at this
    have left : f' (h / 2) = c := by
      have L : HasDerivAt (fun x => c * x) c (h / 2) := by
        simpa using! (hasDerivAt_id' (h / 2)).const_mul c
      exact (uniqueDiffOn_Icc (by linarith) _ m1).eq_deriv _ D.hasDerivWithinAt
        (L.hasDerivWithinAt.congr v1 (v1 _ m1))
    have right : f' (h / 2) = -c := by
      have L : HasDerivAt (fun x => c * (h - x)) (-c) (h / 2) := by
        simpa using! ((hasDerivAt_id' (h / 2)).const_sub h).const_mul c
      exact (uniqueDiffOn_Icc (by linarith) _ m2).eq_deriv _ D.hasDerivWithinAt
        (L.hasDerivWithinAt.congr v2 (v2 _ m2))
    have c0 : c = 0 := by linarith
    intro x hx
    rw [← prim x hx, hc x hx, c0, zero_mul]
  · rw [prim x hx, z x hx, zero_mul]

end Arche.Lessons.InequalitiesTwo.Opial
