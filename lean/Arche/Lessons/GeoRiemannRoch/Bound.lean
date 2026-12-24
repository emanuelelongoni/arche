import Arche.Lessons.GeoRiemannRoch.Energy
import Arche.Lessons.GeoRiemannRoch.Squares

/-! `geo.riemann-roch.poisson.proof`, Step 1: on a compact Riemann surface the energy controls the
square mean of a function of mean zero. -/

open MeasureTheory Set Topology Filter Complex
open scoped ContDiff Manifold ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Arche.Lessons.GeoRiemannRoch.Bound
open Shared Integral Energy

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [T2Space X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] (c : Cutoff X)

/-- The integral over a piece of the surface that lies in a chart. -/
lemma int_piece (e : Chart X) {O : Set ℂ} (hO : IsOpen O) (sub : O ⊆ e.1.target) {G : X → ℝ}
    (hG : AEStronglyMeasurable G (μ c)) :
    ∫ x in e.1.symm '' O, G x ∂(μ c) = ∫ z in O, c.sden e z * G (e.1.symm z) := by
  have oS : IsOpen (e.1.symm '' O) := e.1.symm.isOpen_image_of_subset_source hO sub
  have SS : e.1.symm '' O ⊆ e.1.source := by rintro _ ⟨z, hz, rfl⟩; exact e.1.map_target (sub hz)
  rw [← integral_indicator oS.measurableSet, int_chart c e (hG.indicator oS.measurableSet)
    fun x hx => indicator_of_notMem (fun h => hx (SS h)) _,
    ← integral_indicator e.1.open_target.measurableSet, ← integral_indicator hO.measurableSet]
  congr 1; ext z
  by_cases h : z ∈ O
  · rw [indicator_of_mem h, indicator_of_mem (sub h), indicator_of_mem (show e.1.symm z ∈ e.1.symm '' O from ⟨z, h, rfl⟩), smul_eq_mul]
  · rw [indicator_of_notMem h]
    by_cases h' : z ∈ e.1.target
    · rw [indicator_of_mem h', indicator_of_notMem, smul_zero]
      rintro ⟨y, hy, q⟩
      exact h (e.1.symm.injOn (sub hy) h' q ▸ hy)
    · exact indicator_of_notMem h' _

/-- Open sets that are not empty have a positive measure. -/
instance : (μ c).IsOpenPosMeasure := by
  refine ⟨fun W hW ⟨x, hx⟩ h0 => ?_⟩
  obtain ⟨e, z, hz, rfl⟩ := chart_of x
  let O := e.1.target ∩ e.1.symm ⁻¹' W
  have oO : IsOpen O := e.1.isOpen_inter_preimage_symm hW
  have g0 : ∫⁻ x in e.1.source, W.indicator 1 x ∂(μ c) = 0 := by
    refine le_antisymm ((setLIntegral_le_lintegral _ _).trans ?_) bot_le
    rw [lintegral_indicator_one hW.measurableSet, h0]
  rw [chart_lint c e (measurable_one.indicator hW.measurableSet)] at g0
  have : ∫⁻ z in O, ENNReal.ofReal (c.sden e z) = 0 := by
    refine le_antisymm (le_trans ?_ g0.le) bot_le
    refine (setLIntegral_mono' oO.measurableSet fun y hy => ?_).trans
      (lintegral_mono_set inter_subset_left)
    rw [indicator_of_mem (show e.1.symm y ∈ W from hy.2)]; simp
  rw [setLIntegral_eq_zero_iff' oO.measurableSet
    ((sden_meas c e).mono_measure (Measure.restrict_mono inter_subset_left le_rfl))] at this
  have none : volume O = 0 := by
    refine measure_mono_null (fun y hy => ?_) (ae_iff.1 this)
    simp only [mem_ofPred_eq, Classical.not_imp]
    exact ⟨hy, by simpa using c.sden_pos hy.1⟩
  exact (oO.measure_pos volume ⟨z, hz, hx⟩).ne' none

/-- The energy `D(u,u)`. -/
def D {u v : X → ℝ} (hu : Smooth u) (hv : Smooth v) : ℝ := ∫ x, gr c hu hv x ∂(μ c)

lemma D_nonneg {u : X → ℝ} (hu : Smooth u) : 0 ≤ D c hu hu := integral_nonneg (gr_nonneg c hu)

set_option maxHeartbeats 800000 in
/-- One square. -/
lemma one_square (x : X) : ∃ S : Set X, IsOpen S ∧ x ∈ S ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ u : X → ℝ, ∀ hu : Smooth u, ∃ m : ℝ, ∫ x in S, (u x - m)^2 ∂(μ c) ≤ C * D c hu hu := by
  obtain ⟨e, z, hz, rfl⟩ := chart_of x
  obtain ⟨r, rpos, hr⟩ := Metric.isOpen_iff.1 e.1.open_target z hz
  let d := r / 2
  have hd : 0 < d := by positivity
  let a := z.re - d/2
  let b := z.im - d/2
  let I := Icc a (a+d)
  let J := Icc b (b+d)
  let κ : ℝ × ℝ → ℂ := fun p => p.1 + p.2 * Complex.I
  have cκ : Continuous κ := by unfold κ; fun_prop
  have inT : ∀ s ∈ I, ∀ t ∈ J, ((s:ℂ) + t * Complex.I) ∈ e.1.target := by
    intro s hs t ht
    apply hr
    rw [Metric.mem_ball, dist_eq_norm]
    have q1 : a ≤ s := hs.1
    have q2 : s ≤ a + d := hs.2
    have q3 : b ≤ t := ht.1
    have q4 : t ≤ b + d := ht.2
    simp only [a, b] at q1 q2 q3 q4
    have h1 : |s - z.re| ≤ d/2 := by rw [abs_le]; constructor <;> linarith
    have h2 : |t - z.im| ≤ d/2 := by rw [abs_le]; constructor <;> linarith
    calc _ ≤ _ := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ d/2 + d/2 := by simpa using add_le_add h1 h2
      _ < r := by simp only [d]; linarith
  let Q : Set ℂ := κ '' (I ×ˢ J)
  have cQ : IsCompact Q := (isCompact_Icc.prod isCompact_Icc).image cκ
  have QT : Q ⊆ e.1.target := by rintro _ ⟨⟨s, t⟩, h, rfl⟩; exact inT s h.1 t h.2
  let O : Set ℂ := Ioo a (a+d) ×ℂ Ioo b (b+d)
  have oO : IsOpen O := isOpen_Ioo.reProdIm isOpen_Ioo
  have OQ : O ⊆ Q := fun w hw => ⟨(w.re, w.im),
    ⟨Ioo_subset_Icc_self hw.1, Ioo_subset_Icc_self hw.2⟩, by simp [κ]⟩
  have zO : z ∈ O := ⟨⟨by simp only [a]; linarith, by simp only [a]; linarith⟩,
    ⟨by simp only [b]; linarith, by simp only [b]; linarith⟩⟩
  obtain ⟨M, hM⟩ := cQ.exists_bound_of_continuousOn ((c.σ.smooth e).continuousOn.mono QT)
  have hM' : ∀ w ∈ Q, c.sden e w ≤ M := fun w hw => (le_abs_self _).trans (hM w hw)
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM z (OQ zO))
  refine ⟨e.1.symm '' O, e.1.symm.isOpen_image_of_subset_source oO (OQ.trans QT), ⟨z, zO, rfl⟩,
    M * (2 * d^2), by positivity, fun u hu => ?_⟩
  let U := u ∘ e.1.symm
  have dU : ∀ s ∈ I, ∀ t ∈ J, HasFDerivAt U (fderiv ℝ U ((s:ℂ) + t * Complex.I))
      ((s:ℂ) + t * Complex.I) := fun s hs t ht =>
    ((hu.at e (inT s hs t ht)).differentiableAt (by simp)).hasFDerivAt
  have cU : ContinuousOn U Q := (hu e).continuousOn.mono QT
  have cD : ∀ v, ContinuousOn (fun w => fderiv ℝ U w v) Q := fun v w hw =>
    (((hu.at e (QT hw)).fderiv_right (m := ∞) (by simp)).continuousAt.clm_apply
      continuousAt_const).continuousWithinAt
  have mp : MapsTo κ (I ×ˢ J) Q := mapsTo_image _ _
  obtain ⟨m, hm⟩ := Squares.square (g := fun s t => U (s + t * Complex.I))
    (gx := fun s t => fderiv ℝ U (s + t * Complex.I) 1)
    (gy := fun s t => fderiv ℝ U (s + t * Complex.I) Complex.I) hd
    (fun s hs t ht => by
      have l : HasDerivAt (fun s : ℝ => (s:ℂ) + t * Complex.I) 1 s := by
        simpa using ((hasDerivAt_id s).ofReal_comp).add_const ((t:ℂ) * Complex.I)
      exact (dU s hs t ht).comp_hasDerivAt s l)
    (fun s hs t ht => by
      have l : HasDerivAt (fun t : ℝ => (s:ℂ) + t * Complex.I) Complex.I t := by
        simpa using ((hasDerivAt_id t).ofReal_comp.mul_const Complex.I).const_add (s:ℂ)
      exact (dU s hs t ht).comp_hasDerivAt t l)
    (cU.comp cκ.continuousOn mp) ((cD 1).comp cκ.continuousOn mp)
    ((cD Complex.I).comp cκ.continuousOn mp)
  -- the plane as `ℝ × ℝ`
  have pl : ∀ G : ℂ → ℝ, ∫ w in Q, G w = ∫ p in I ×ˢ J, G (κ p) := by
    intro G
    have v := Complex.volume_preserving_equiv_real_prod.symm
    have := v.setIntegral_preimage_emb Complex.measurableEquivRealProd.symm.measurableEmbedding G Q
    rw [← this]
    have k : ∀ p, Complex.measurableEquivRealProd.symm p = κ p := fun p => by
      apply Complex.ext <;> simp [κ, Complex.measurableEquivRealProd]
    have pre : Complex.measurableEquivRealProd.symm ⁻¹' Q = I ×ˢ J := by
      ext p; rw [mem_preimage, k]; constructor
      · rintro ⟨q, hq, h⟩
        have h1 := congrArg re h
        have h2 := congrArg im h
        simp [κ] at h1 h2
        rwa [show p = q from Prod.ext h1.symm h2.symm]
      · intro h; exact ⟨p, h, rfl⟩
    rw [pre]; simp_rw [k]
  have iGr : ContinuousOn (fun w => fderiv ℝ U w 1 ^2 + fderiv ℝ U w Complex.I ^2) Q :=
    ((cD 1).pow 2).add ((cD Complex.I).pow 2)
  have hm' : ∫ w in Q, (U w - m)^2 ≤ 2 * d^2 * ∫ w in Q, (fderiv ℝ U w 1 ^2
      + fderiv ℝ U w Complex.I ^2) := by rw [pl, pl]; exact hm
  refine ⟨m, ?_⟩
  have c1 : Continuous fun x => (u x - m)^2 := (hu.continuous.sub continuous_const).pow 2
  have iq : IntegrableOn (fun w => (U w - m)^2) Q :=
    ((cU.sub continuousOn_const).pow 2).integrableOn_compact cQ
  rw [int_piece c e oO (OQ.trans QT) c1.aestronglyMeasurable]
  have energy : ∫ w in Q, (fderiv ℝ U w 1 ^2 + fderiv ℝ U w Complex.I ^2) ≤ D c hu hu := by
    have e0 : ∫ w in Q, (fderiv ℝ U w 1 ^2 + fderiv ℝ U w Complex.I ^2)
        = ∫ w in O, (fderiv ℝ U w 1 ^2 + fderiv ℝ U w Complex.I ^2) := by
      have : (O : Set ℂ) =ᵐ[volume] Q := by
        have v := Complex.volume_preserving_equiv_real_prod
        have QE : Q = Complex.measurableEquivRealProd ⁻¹' (I ×ˢ J) := by
          ext w; constructor
          · rintro ⟨q, hq, rfl⟩; simpa [κ, Complex.measurableEquivRealProd] using hq
          · intro h; exact ⟨(w.re, w.im), h, by simp [κ]⟩
        have OE : O = Complex.measurableEquivRealProd ⁻¹' (Ioo a (a+d) ×ˢ Ioo b (b+d)) := rfl
        rw [QE, OE]
        refine v.quasiMeasurePreserving.preimage_ae_eq ?_
        rw [Measure.volume_eq_prod]
        exact Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc
      exact (setIntegral_congr_set this).symm
    rw [e0, D]
    calc _ = ∫ x in e.1.symm '' O, gr c hu hu x ∂(μ c) := by
          rw [int_piece c e oO (OQ.trans QT) (quot_smooth c _).continuous.aestronglyMeasurable]
          refine setIntegral_congr_fun oO.measurableSet fun w hw => ?_
          have q := quot_spec c (gradF u u hu hu) e (QT (OQ hw))
          rw [smul_eq_mul] at q
          rw [← q]; simp only [gradF, U]; ring
      _ ≤ _ := setIntegral_le_integral (integrable c (quot_smooth c _).continuous)
          (ae_of_all _ (gr_nonneg c hu))
  calc _ ≤ ∫ w in O, M * (U w - m)^2 := by
        refine setIntegral_mono_on ?_ ((iq.mono_set OQ).const_mul M) oO.measurableSet
          fun w hw => mul_le_mul_of_nonneg_right (hM' w (OQ hw)) (sq_nonneg _)
        exact (((c.σ.smooth e).continuousOn.mono QT).mul
          ((cU.sub continuousOn_const).pow 2)).integrableOn_compact cQ |>.mono_set OQ
    _ ≤ ∫ w in Q, M * (U w - m)^2 := setIntegral_mono_set (iq.const_mul M)
        (ae_of_all _ fun w => mul_nonneg M0 (sq_nonneg _)) (ae_of_all _ OQ)
    _ ≤ M * (2 * d^2 * D c hu hu) := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hm'.trans
          (mul_le_mul_of_nonneg_left energy (by positivity))) M0
    _ = _ := by ring

/-- **Step 1.** The energy controls the function. -/
theorem bound [ConnectedSpace X] : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : X → ℝ, ∀ hu : Smooth u,
    ∫ x, u x ∂(μ c) = 0 → ∫ x, u x ^2 ∂(μ c) ≤ C * D c hu hu := by
  classical
  choose S oS mS A A0 hA using one_square c
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover S oS
    fun x _ => mem_iUnion.2 ⟨x, mS x⟩
  choose m hm using hA
  -- neighbouring squares
  have near : ∀ x y, (S x ∩ S y).Nonempty → ∃ B : ℝ, 0 ≤ B ∧ ∀ u hu,
      (m x u hu - m y u hu)^2 ≤ B * D c hu hu := by
    intro x y hxy
    let W := S x ∩ S y
    have oW : IsOpen W := (oS x).inter (oS y)
    have pW : 0 < (μ c).real W :=
      ENNReal.toReal_pos (oW.measure_pos _ hxy).ne' (measure_ne_top _ _)
    refine ⟨((μ c).real W)⁻¹ * (2 * A x + 2 * A y), by have := A0 x; have := A0 y; positivity,
      fun u hu => ?_⟩
    have sq : ∀ a : ℝ, Integrable (fun x => (u x - a)^2) (μ c) := fun a =>
      integrable c ((hu.continuous.sub continuous_const).pow 2)
    have le : ∀ a, ∀ z, W ⊆ S z → ∫ x in W, (u x - a)^2 ∂(μ c) ≤ ∫ x in S z, (u x - a)^2 ∂(μ c) :=
      fun a z h => setIntegral_mono_set (sq a).integrableOn (ae_of_all _ fun _ => sq_nonneg _)
        (ae_of_all _ h)
    have k : (m x u hu - m y u hu)^2 * (μ c).real W ≤
        2 * ∫ t in W, (u t - m x u hu)^2 ∂(μ c) + 2 * ∫ t in W, (u t - m y u hu)^2 ∂(μ c) := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add ((sq _).integrableOn.const_mul _) ((sq _).integrableOn.const_mul _)]
      have : ∫ _ in W, (m x u hu - m y u hu)^2 ∂(μ c) = (m x u hu - m y u hu)^2 * (μ c).real W := by
        simp [mul_comm]
      rw [← this]
      refine integral_mono (integrable_const _)
        (((sq _).integrableOn.const_mul _).add ((sq _).integrableOn.const_mul _)) fun t => ?_
      simp only
      nlinarith [sq_nonneg ((u t - m x u hu) + (u t - m y u hu))]
    have k1 := (le (m x u hu) x inter_subset_left).trans (hm x u hu)
    have k2 := (le (m y u hu) y inter_subset_right).trans (hm y u hu)
    rw [mul_assoc, ← div_eq_inv_mul, le_div_iff₀ pW]
    linarith
  -- any two squares are joined by a chain
  obtain ⟨x0⟩ := (inferInstance : Nonempty X)
  obtain ⟨p, hp, -⟩ := mem_iUnion₂.1 (hT (mem_univ x0))
  let R : T → T → Prop := fun x y => (S x ∩ S y).Nonempty
  let p0 : T := ⟨p, hp⟩
  have chain : ∀ y : T, Relation.ReflTransGen R p0 y := by
    by_contra h
    push Not at h
    obtain ⟨y, hy⟩ := h
    let P := ⋃ z : {z : T // Relation.ReflTransGen R p0 z}, S z.1
    let N := ⋃ z : {z : T // ¬ Relation.ReflTransGen R p0 z}, S z.1
    have cov : (univ : Set X) ⊆ P ∪ N := fun x hx => by
      obtain ⟨z, hz, h⟩ := mem_iUnion₂.1 (hT hx)
      by_cases k : Relation.ReflTransGen R p0 ⟨z, hz⟩
      · exact Or.inl (mem_iUnion.2 ⟨⟨⟨z, hz⟩, k⟩, h⟩)
      · exact Or.inr (mem_iUnion.2 ⟨⟨⟨z, hz⟩, k⟩, h⟩)
    obtain ⟨x, -, h1, h2⟩ := isPreconnected_univ (α := X) P N
      (isOpen_iUnion fun _ => oS _) (isOpen_iUnion fun _ => oS _) cov
      ⟨p, mem_univ _, mem_iUnion.2 ⟨⟨p0, .refl⟩, mS p⟩⟩
      ⟨y, mem_univ _, mem_iUnion.2 ⟨⟨y, hy⟩, mS y⟩⟩
    obtain ⟨z, hz⟩ := mem_iUnion.1 h1
    obtain ⟨w, hw⟩ := mem_iUnion.1 h2
    exact w.2 (z.2.tail ⟨x, hz, hw⟩)
  have far : ∀ y : T, ∃ B : ℝ, 0 ≤ B ∧ ∀ u hu,
      (m y u hu - m p u hu)^2 ≤ B * D c hu hu := by
    intro y
    induction chain y with
    | refl => exact ⟨0, le_rfl, fun u hu => by simp [p0]⟩
    | tail _ h ih =>
      obtain ⟨B, B0, hB⟩ := ih
      obtain ⟨B', B0', hB'⟩ := near _ _ h
      refine ⟨2*B + 2*B', by positivity, fun u hu => ?_⟩
      have h1 := hB u hu
      have h2 := hB' u hu
      rename_i y z _
      nlinarith [sq_nonneg ((m z u hu - m y u hu) - (m y u hu - m p u hu)),
        sq_nonneg (m y u hu - m z u hu)]
  choose B B0 hB using far
  let C := ∑ y : T, (2 * A y + 2 * B y * (μ c).real (S y))
  refine ⟨C, Finset.sum_nonneg fun y _ => by
    have := A0 y; have := B0 y; have : 0 ≤ (μ c).real (S y) := measureReal_nonneg; positivity,
    fun u hu h0 => ?_⟩
  have sq : ∀ a : ℝ, Integrable (fun x => (u x - a)^2) (μ c) := fun a =>
    integrable c ((hu.continuous.sub continuous_const).pow 2)
  let a := m p u hu
  have all : ∫ x, (u x - a)^2 ∂(μ c) ≤ C * D c hu hu := by
    calc _ ≤ ∫ x, ∑ y : T, (S y).indicator (fun x => (u x - a)^2) x ∂(μ c) := by
          refine integral_mono (sq a) (integrable_finsetSum _ fun y _ =>
            (sq a).indicator (oS y).measurableSet) fun x => ?_
          obtain ⟨z, hz, h⟩ := mem_iUnion₂.1 (hT (mem_univ x))
          have : (S z).indicator (fun x => (u x - a)^2) x = (u x - a)^2 := by
            rw [indicator_of_mem h]
          refine this.symm.le.trans ?_
          exact Finset.single_le_sum
            (f := fun y : T => (S y).indicator (fun x => (u x - a)^2) x)
            (fun y _ => indicator_nonneg (fun _ _ => sq_nonneg _) _)
            (Finset.mem_univ (⟨z, hz⟩ : T))
      _ = ∑ y : T, ∫ x in S y, (u x - a)^2 ∂(μ c) := by
          have ii : ∀ y : T, Integrable ((S y).indicator (fun x => (u x - a)^2)) (μ c) :=
            fun y => (sq a).indicator (oS y).measurableSet
          rw [integral_finsetSum _ fun y _ => ii y]
          exact Finset.sum_congr rfl fun y _ => integral_indicator (oS y).measurableSet
      _ ≤ ∑ y : T, (2 * A y + 2 * B y * (μ c).real (S y)) * D c hu hu := by
          refine Finset.sum_le_sum fun y _ => ?_
          have h1 : ∫ x in S y, (u x - a)^2 ∂(μ c) ≤
              2 * ∫ x in S y, (u x - m y u hu)^2 ∂(μ c)
                + 2 * (m y u hu - a)^2 * (μ c).real (S y) := by
            have : ∫ _ in S y, 2 * (m y u hu - a)^2 ∂(μ c)
                = 2 * (m y u hu - a)^2 * (μ c).real (S y) := by simp [mul_comm]
            rw [← this, ← integral_const_mul,
              ← integral_add ((sq _).integrableOn.const_mul _) (integrable_const _)]
            refine integral_mono (sq _).integrableOn
              (((sq _).integrableOn.const_mul _).add (integrable_const _)) fun t => ?_
            simp only
            nlinarith [sq_nonneg ((u t - m y u hu) - (m y u hu - a))]
          have h2 := hm y u hu
          have h3 := mul_le_mul_of_nonneg_right (hB y u hu)
            (measureReal_nonneg (μ := μ c) (s := S y))
          nlinarith
      _ = _ := by rw [← Finset.sum_mul]
  have ex : ∫ x, (u x - a)^2 ∂(μ c) = ∫ x, u x ^2 ∂(μ c) + a^2 * (μ c).real univ := by
    have : ∀ x, (u x - a)^2 = u x ^2 - 2 * a * u x + a^2 := fun x => by ring
    simp_rw [this]
    have i1 : Integrable (fun x => u x ^2) (μ c) := integrable c (hu.continuous.pow 2)
    have i2 : Integrable u (μ c) := integrable c hu.continuous
    rw [integral_add (by exact i1.sub (i2.const_mul _)) (integrable_const _),
      integral_sub i1 (i2.const_mul _), integral_const_mul, h0]
    simp [mul_comm]
  have : 0 ≤ a^2 * (μ c).real univ := by have := measureReal_nonneg (μ := μ c) (s := univ); positivity
  linarith

end Arche.Lessons.GeoRiemannRoch.Bound
