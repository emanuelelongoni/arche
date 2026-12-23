import Mathlib

noncomputable section
namespace Arche.Lessons.Hyperbolic.Area
open Real UpperHalfPlane MeasureTheory Set

open scoped MatrixGroups Pointwise ENNReal NNReal

/-- geo.hyperbolic.area.proof, step 1. The real Jacobian also handles reflections. -/
theorem invariant (g : GL (Fin 2) ℝ) (s : Set ℍ) (hs : MeasurableSet s) :
    volume (g • s) = volume s := by
  rw [volume_eq_lintegral, volume_eq_lintegral, ← Set.image_smul, Set.image_image]
  have inj : Set.InjOn (fun z ↦ ↑(g • ofComplex z) : ℂ → ℂ) (UpperHalfPlane.coe '' s) :=
    .image_of_comp <| by simp
  have m := measurableEmbedding_coe.measurableSet_image.mpr hs
  have jac := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume m
    (Set.forall_mem_image.mpr fun z hz ↦
      (hasStrictFDerivAt_smul g _).hasFDerivAt.hasFDerivWithinAt)
    inj (fun z ↦ ↑((1 / ‖z.im‖₊) ^ 2 : NNReal))
  convert jac using 1
  · simp [Set.image_image]
  · apply setLIntegral_congr_fun m
    rintro _ ⟨τ, -, rfl⟩
    simp only [← Real.eNorm_eq_ofReal_abs, eNorm_eq_nnNorm]
    have sign : ‖(SignType.sign g.val.det : ℝ)‖₊ = 1 := by
      rcases g.det_ne_zero.lt_or_gt with h | h <;> simp [h]
    have det := g.det_ne_zero
    have dn := denom_ne_zero g τ
    norm_cast
    ext
    simp [det_smulFDeriv, *, im_smul_eq_div_normSq, Complex.normSq_eq_norm_sq, field]

def strip (a b : ℝ) : Set ℍ :=
  {z | z.re ∈ Icc a b ∧ 1 ≤ ‖(z : ℂ)‖}

lemma vertical {c : ℝ} (hc : 0 < c) :
    (∫⁻ y : ℝ in Ici c, ENNReal.ofReal (1 / y ^ 2)) = ENNReal.ofReal (1/c) := by
  rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici]
  have h := integral_Ioi_rpow_of_lt (a := -2) (by norm_num) hc
  have i := integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) hc
  norm_num [rpow_neg, hc.le] at h
  have e : (fun y : ℝ => y ^ (-2 : ℝ)) = fun y => 1/y^2 := by
    funext y
    rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, rpow_intCast]
    simp [one_div]
  simp only [e] at i h
  rw [← ofReal_integral_eq_lintegral_ofReal i (ae_of_all _ fun y => by positivity)]
  congr 1
  simpa [one_div] using h

lemma horizontal {a b : ℝ} (ha : -1 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    (∫⁻ x : ℝ in Ioo a b, ENNReal.ofReal (1 / √(1-x^2))) =
      ENNReal.ofReal (arcsin b - arcsin a) := by
  have d : ∀ x ∈ Ioo a b, HasDerivAt arcsin (1 / √(1-x^2)) x :=
    fun x hx => hasDerivAt_arcsin (ha.trans_lt hx.1).ne' (hx.2.trans_le hb).ne
  have i := intervalIntegral.intervalIntegrable_deriv_of_nonneg
    (a := a) (b := b) (g' := fun x => 1 / √(1-x^2)) continuous_arcsin.continuousOn
    (by rw [min_eq_left hab, max_eq_right hab]; exact d) (fun x _ => by positivity)
  have f := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    continuous_arcsin.continuousOn d i
  rw [intervalIntegral.integral_of_le hab] at f
  rw [← f, ofReal_integral_eq_lintegral_ofReal i.1 (ae_of_all _ fun x => by positivity),
    Measure.restrict_congr_set Ioo_ae_eq_Ioc]


lemma strip_volume {a b : ℝ} (ha : -1 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    volume (strip a b) = ENNReal.ofReal (arcsin b - arcsin a) := by
  let S : Set ℂ := {z | z.re ∈ Icc a b ∧ 0 < z.im ∧ 1 ≤ ‖z‖}
  have m : MeasurableSet S := by unfold S; measurability
  have e : UpperHalfPlane.coe '' strip a b = S := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨hw.1, w.im_pos, hw.2⟩
    · intro h
      exact ⟨⟨z,h.2.1⟩, ⟨h.1,h.2.2⟩,rfl⟩
  rw [volume_eq_lintegral, e, ← lintegral_indicator m,
    ← Complex.volume_preserving_equiv_real_prod.symm.lintegral_comp_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding,
    ← horizontal ha hb hab, ← lintegral_indicator measurableSet_Ioo]
  have mf : Measurable (S.indicator (fun z : ℂ => (↑((1 / ‖z.im‖₊)^2 : NNReal) : ℝ≥0∞))) :=
    Measurable.indicator (by fun_prop) m
  rw [Measure.volume_eq_prod, lintegral_prod _ (by exact (mf.comp Complex.measurableEquivRealProd.symm.measurable).aemeasurable)]
  have ne (c : ℝ) : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ c := by simp [ae_iff]
  apply lintegral_congr_ae
  filter_upwards [ne a, ne b] with x xa xb
  change (∫⁻ y : ℝ, S.indicator _ (⟨x,y⟩ : ℂ)) = _
  by_cases hx : x ∈ Ioo a b
  · have h₁ := ha.trans_lt hx.1
    have h₂ := hx.2.trans_le hb
    have hp : 0 < 1-x^2 := by nlinarith
    rw [indicator_of_mem hx, ← vertical (sqrt_pos.2 hp), ← lintegral_indicator measurableSet_Ici]
    apply lintegral_congr
    intro y
    have iff : (⟨x,y⟩ : ℂ) ∈ S ↔ √(1-x^2) ≤ y := by
      change x ∈ Icc a b ∧ 0 < y ∧ 1 ≤ ‖(⟨x,y⟩ : ℂ)‖ ↔ _
      have eq := Complex.sq_norm (⟨x,y⟩ : ℂ)
      change ‖(⟨x,y⟩ : ℂ)‖^2 = x*x+y*y at eq
      constructor
      · intro h
        exact (sqrt_le_iff).2 ⟨h.2.1.le, by nlinarith [h.2.2]⟩
      · intro h
        exact ⟨Ioo_subset_Icc_self hx, (sqrt_pos.2 hp).trans_le h,
          by nlinarith [norm_nonneg (⟨x,y⟩ : ℂ), (sqrt_le_iff.mp h).2]⟩
    by_cases h : √(1-x^2) ≤ y
    · rw [indicator_of_mem (iff.mpr h), indicator_of_mem (show y ∈ Ici _ from h)]
      have hy := (sqrt_pos.2 hp).trans_le h
      rw [← ENNReal.ofReal_coe_nnreal]
      congr 1
      simp [abs_of_pos hy]
    · rw [indicator_of_notMem (mt iff.mp h), indicator_of_notMem (show y ∉ Ici _ from h)]
  · rw [indicator_of_notMem hx]
    have hn : ∀ y : ℝ, (⟨x,y⟩ : ℂ) ∉ S :=
      fun _ h => hx ⟨lt_of_le_of_ne h.1.1 xa.symm, lt_of_le_of_ne h.1.2 xb⟩
    simp [hn]


/-- geo.hyperbolic.area.proof, normalized triangle with one or more ideal vertices. -/
theorem ideal {α β : ℝ} (ha : 0 ≤ α) (hb : 0 ≤ β) (hs : α+β ≤ π) :
    volume (strip (-cos α) (cos β)) = ENNReal.ofReal (π-α-β) := by
  have h : -cos α ≤ cos β := by
    rw [← cos_pi_sub]
    exact cos_le_cos_of_nonneg_of_le_pi hb (by linarith) (by linarith)
  rw [strip_volume (neg_le_neg (cos_le_one α)) (cos_le_one β) h, arcsin_neg]
  have A := arccos_cos ha (show α ≤ π by linarith)
  have B := arccos_cos hb (show β ≤ π by linarith)
  unfold arccos at A B
  congr 1
  linarith


-- A side on a vertical line at a, and the parallel ray through the third vertex at b.
-- The real center and radius of the opposite semicircle are packaged as w.re and w.im.
def cap (a b : ℝ) (w : ℍ) : Set ℍ :=
  {z | z.re ∈ Icc a b ∧ w.im^2 ≤ (z.re-w.re)^2 + z.im^2}

def θ (w : ℍ) (x : ℝ) := arccos ((x-w.re)/w.im)

lemma affine (w z : ℍ) :
    (w.toSL2R • z).re = w.re+w.im*z.re ∧ (w.toSL2R • z).im = w.im*z.im := by
  have hn : (↑√w.im : ℂ) ≠ 0 := by simpa [Real.sqrt_ne_zero'] using w.im_pos
  have e : ((w.toSL2R • z : ℍ) : ℂ) = w.re + w.im * (z : ℂ) := by
    rw [coe_specialLinearGroup_apply]
    simp
    have sq : (↑√w.im : ℂ)^2 = w.im := by exact_mod_cast sq_sqrt w.im_pos.le
    field_simp
    linear_combination (z : ℂ)*sq
  exact ⟨by simpa using congrArg Complex.re e,by simpa using congrArg Complex.im e⟩

lemma cap_volume {a b : ℝ} (w : ℍ) (hab : a ≤ b)
    (ha : (a-w.re)^2 ≤ w.im^2) (hb : (b-w.re)^2 ≤ w.im^2) :
    volume (cap a b w) = ENNReal.ofReal (θ w a - θ w b) := by
  have hw := w.im_pos
  let l := (a-w.re)/w.im
  let u := (b-w.re)/w.im
  have eq : cap a b w = w.toSL2R • strip l u := by
    ext z
    obtain ⟨p,rfl⟩ := MulAction.surjective w.toSL2R z
    rw [Set.smul_mem_smul_set_iff]
    obtain ⟨x,y⟩ := affine w p
    have sq := Complex.sq_norm (p : ℂ)
    change ‖(p : ℂ)‖^2 = p.re*p.re+p.im*p.im at sq
    simp only [cap,strip,mem_ofPred_eq,mem_Icc,x,y,l,u,div_le_iff₀ hw,le_div_iff₀ hw]
    rw [add_sub_cancel_left,mul_pow,mul_pow,← mul_add,le_mul_iff_one_le_right (by positivity)]
    have := norm_nonneg (p : ℂ)
    constructor <;> rintro ⟨⟨h,k⟩,j⟩ <;> refine ⟨⟨by linarith,by linarith⟩,by nlinarith⟩
  have ms : MeasurableSet (strip l u) := by
    unfold strip
    exact (measurableSet_Icc.preimage (by fun_prop : Measurable UpperHalfPlane.re)).inter
      (measurableSet_le measurable_const (by fun_prop : Measurable (fun z : ℍ => ‖(z : ℂ)‖)))
  have m : volume (w.toSL2R • strip l u) = volume (strip l u) :=
    invariant (Matrix.SpecialLinearGroup.mapGL ℝ w.toSL2R) _ ms
  rw [eq,m,strip_volume ((le_div_iff₀ hw).2 (by nlinarith))
    ((div_le_iff₀ hw).2 (by nlinarith)) (div_le_div_of_nonneg_right (by linarith) hw.le)]
  unfold θ arccos
  congr 1; ring

def finiteRegion (a b : ℝ) (w v : ℍ) : Set ℍ :=
  {z | z ∈ cap a b w ∧ (z.re-v.re)^2 + z.im^2 ≤ v.im^2}

lemma edge_null (v : ℍ) :
    volume {z : ℍ | (z.re-v.re)^2 + z.im^2 = v.im^2} = 0 := by
  rw [volume_eq_lintegral]
  apply setLIntegral_measure_zero
  apply measure_mono_null _ (Measure.addHaar_sphere volume (v.re : ℂ) v.im)
  rintro _ ⟨z,h,rfl⟩
  rw [Metric.mem_sphere,dist_eq_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) v.im_pos.le).mp
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im,sub_zero]
  change (z.re-v.re)^2 + z.im^2 = v.im^2 at h
  simpa [sq] using h


-- The two arcs meet over b. Their heights over a are ordered, with v higher.
structure Arcs (a b : ℝ) (w v : ℍ) : Prop where
  width : a < b
  low : (a-w.re)^2 < w.im^2
  high : w.im^2-(a-w.re)^2 < v.im^2-(a-v.re)^2
  meet : w.im^2-(b-w.re)^2 = v.im^2-(b-v.re)^2
  third : (b-w.re)^2 < w.im^2

lemma Arcs.order {a b : ℝ} {w v : ℍ} (h : Arcs a b w v) : v.re < w.re := by
  by_contra! e
  nlinarith [h.high,h.meet,mul_nonneg (sub_nonneg.mpr h.width.le) (sub_nonneg.mpr e)]

lemma Arcs.subset {a b : ℝ} {w v : ℍ} (h : Arcs a b w v) : cap a b v ⊆ cap a b w := by
  rintro z ⟨xz,yz⟩
  exact ⟨xz,by nlinarith [h.meet,mul_nonneg (sub_nonneg.mpr xz.2) (sub_nonneg.mpr h.order.le)]⟩

lemma subtract {a b : ℝ} {w v : ℍ} (h : Arcs a b w v) :
    volume (finiteRegion a b w v) = volume (cap a b w) - volume (cap a b v) := by
  have sub := h.subset
  have m : MeasurableSet (cap a b v) := by
    unfold cap
    exact (measurableSet_Icc.preimage (by fun_prop : Measurable UpperHalfPlane.re)).inter
      (measurableSet_le measurable_const (by fun_prop : Measurable (fun z : ℍ => (z.re-v.re)^2 + z.im^2)))
  have fin : volume (cap a b v) ≠ ∞ := by
    rw [cap_volume v h.width.le (by linarith [h.low,h.high]) (by linarith [h.third,h.meet])]
    exact ENNReal.ofReal_ne_top
  rw [← measure_sdiff sub m.nullMeasurableSet fin]
  apply measure_congr
  have ne : ∀ᵐ z : ℍ ∂volume, (z.re-v.re)^2 + z.im^2 ≠ v.im^2 := by
    simpa [ae_iff] using edge_null v
  filter_upwards [ne] with z hz
  simp only [finiteRegion,cap,mem_ofPred_eq,mem_sdiff]
  grind

/-- geo.hyperbolic.area.proof, step 3. In the vertical-side model the angles at
A, B and C are respectively π − θ w a, θ v a and θ w b − θ v b. -/
theorem finite_area {a b : ℝ} {w v : ℍ} (h : Arcs a b w v) :
    volume (finiteRegion a b w v) =
      ENNReal.ofReal (π - (π - θ w a) - θ v a - (θ w b - θ v b)) := by
  have δ : θ v b ≤ θ v a :=
    antitone_arccos (div_le_div_of_nonneg_right (by linarith [h.width]) v.im_pos.le)
  rw [subtract h,cap_volume w h.width.le h.low.le h.third.le,
    cap_volume v h.width.le (by linarith [h.low,h.high]) (by linarith [h.third,h.meet]),
    ← ENNReal.ofReal_sub _ (sub_nonneg.mpr δ)]
  congr 1; ring

/-- Closed triangles in vertical-side coordinates, transported by Möbius maps.
The ideal case permits either or both endpoints on the real axis. -/
inductive Triangle : Set ℍ → ℝ → ℝ → ℝ → Prop
  | ideal (g : GL (Fin 2) ℝ) {α β : ℝ} (ha : 0 ≤ α) (hb : 0 ≤ β) (hs : α+β < π) :
    Triangle (g • strip (-cos α) (cos β)) α β 0
  | finite (g : GL (Fin 2) ℝ) {a b : ℝ} {w v : ℍ} (h : Arcs a b w v) :
    Triangle (g • finiteRegion a b w v) (π - θ w a) (θ v a) (θ w b - θ v b)

/-- Angle defect for both coordinate presentations. Arbitrary corners: `AreaTriangle.area`. -/
theorem defect {T : Set ℍ} {α β γ : ℝ} (h : Triangle T α β γ) :
    volume T = ENNReal.ofReal (π-α-β-γ) := by
  cases h with
  | ideal g ha hb hs => rw [measure_smul,ideal ha hb hs.le,sub_zero]
  | finite g h => rw [measure_smul,finite_area h]

end Arche.Lessons.Hyperbolic.Area
