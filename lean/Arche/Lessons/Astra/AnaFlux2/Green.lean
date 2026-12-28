import Arche.Lessons.PlaneFlows.Flux
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

open Set Filter Topology Metric Complex MeasureTheory
namespace Arche.Lessons.Astra.AnaFlux2.Green
open Arche.Lessons.PlaneFlows Shared Jump Flux
noncomputable section

-- Localize PlaneFlows.Flux.null and Flux.formula to a single arc.
lemma null {x v : ℝ → ℂ} {a b : ℝ} (h : Arc x v a b) : volume (x '' Icc a b) = 0 := by
  have e : x '' Icc a b = (fun z : ℂ => x z.re) '' {z | z.re ∈ Icc a b} := by
    ext w; constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨(t:ℂ), by simpa using ht, by simp⟩
    · rintro ⟨z, hz, rfl⟩; exact ⟨z.re, hz, rfl⟩
  rw [e]
  refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (f' := fun z : ℂ => (ContinuousLinearMap.toSpanSingleton ℝ (v z.re)).comp reCLM)
    (fun z hz => (h.deriv z.re hz).hasFDerivWithinAt.comp z reCLM.hasFDerivAt.hasFDerivWithinAt (fun _ ht => ht)) ?_
  intro z _
  by_contra hd
  have inj := LinearMap.ker_eq_bot'.1
    ((LinearMap.equivOfDetNeZero _ hd).ker) I (by
      simp [LinearMap.equivOfDetNeZero])
  exact I_ne_zero inj

/-- Step 3. -/
theorem arcFormula {x v : ℝ → ℂ} {a b : ℝ} (h : Arc x v a b) (cx : Continuous x) (cv : Continuous v) {φ : ℂ → ℂ} (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) :
    Integrable (fun z => dbar φ z * arcInt x v a b z) ∧
    ∫ t in a..b, φ (x t) * v t = (Real.pi : ℂ)⁻¹ * ∫ z, dbar φ z * arcInt x v a b z := by
  have hP := h.le
  obtain ⟨R, hR, hb⟩ := bound hφ hc
  have cd := cont_dbar hφ
  have d0 {z : ℂ} (hz : R ≤ ‖z‖) : dbar φ z = 0 := by rw [dbar, (hb z hz).2]; simp
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0:ℂ) R).exists_bound_of_continuousOn cd.continuousOn
  obtain ⟨V, hV⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn cv.continuousOn
  obtain ⟨X, hX⟩ := h.isCompact.isBounded.exists_norm_le
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by simp [hR.le]))
  let H := fun u : ℂ => (Iic (R + X)).indicator (fun r : ℝ => r⁻¹) ‖u‖
  have iH : Integrable H := kernel _
  let k := fun (t : ℝ) (z : ℂ) => dbar φ z * (v t / (x t - z))
  have bd (t) (ht : t ∈ Icc a b) (z : ℂ) : ‖k t z‖ ≤ C * V * H (z - x t) := by
    have hV0 : 0 ≤ V := (norm_nonneg _).trans (hV t ht)
    rcases le_or_gt R ‖z‖ with hz | hz
    · simp only [k, d0 hz, zero_mul, norm_zero]
      refine mul_nonneg (mul_nonneg hC0 hV0) ?_
      simp only [H, indicator_apply]
      split_ifs
      · exact inv_nonneg.2 (norm_nonneg _)
      · exact le_rfl
    · have h1 : ‖z - x t‖ ∈ Iic (R + X) :=
        (norm_sub_le _ _).trans (add_le_add hz.le (hX _ ⟨t, ht, rfl⟩))
      simp only [k, H, indicator_of_mem h1, norm_mul, norm_div]
      rw [norm_sub_rev (x t) z, mul_assoc, div_eq_mul_inv]
      gcongr
      · exact hC z (by simpa using hz.le)
      · exact hV t ht
  have mk : Measurable (Function.uncurry k) := by
    simp only [k, Function.uncurry_def]
    exact (cd.measurable.comp measurable_snd).mul ((cv.measurable.comp measurable_fst).div
      ((cx.measurable.comp measurable_fst).sub measurable_snd))
  have ae : ∀ᵐ t ∂(volume.restrict (Ioc a b)), t ∈ Icc a b :=
    (ae_restrict_mem measurableSet_Ioc).mono fun t ht => Ioc_subset_Icc_self ht
  have it (t : ℝ) : Integrable fun z => C * V * H (z - x t) := (iH.comp_sub_right (x t)).const_mul _
  have ik : Integrable (Function.uncurry k) ((volume.restrict (Ioc a b)).prod volume) := by
    refine (integrable_prod_iff mk.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [ae] with t ht
      exact (it t).mono' (mk.of_uncurry_left (x := t)).aestronglyMeasurable
        (Eventually.of_forall (bd t ht))
    · refine Integrable.mono' (g := fun _ => C * V * ∫ u, H u) (integrable_const _)
        mk.aestronglyMeasurable.norm.integral_prod_right' ?_
      filter_upwards [ae] with t ht
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), ← integral_const_mul,
        ← integral_sub_right_eq_self (fun u => C * V * H u) (x t)]
      exact integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (it t)
        (Eventually.of_forall (bd t ht))
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have inner (t : ℝ) : φ (x t) * v t = (Real.pi : ℂ)⁻¹ * ∫ z, k t z := by
    have p := pompeiu hφ hc (x t)
    have : ∫ z, k t z = (-v t) * ∫ z, dbar φ z / (z - x t) := by
      rw [← integral_const_mul]
      congr 1; ext z
      simp only [k]
      rw [← neg_sub z (x t), div_neg]; ring
    rw [this, p]; field_simp
  have eq (z : ℂ) : ∫ t in Ioc a b, k t z = dbar φ z * arcInt x v a b z := by
    simp only [k, arcInt, intervalIntegral.integral_of_le hP, integral_const_mul]
  constructor
  · simpa only [Function.uncurry_apply_pair, eq] using ik.integral_prod_right
  calc ∫ t in a..b, φ (x t) * v t
      = (Real.pi : ℂ)⁻¹ * ∫ t in Ioc a b, ∫ z, k t z := by
        rw [intervalIntegral.integral_of_le hP, ← integral_const_mul]
        simp only [inner]
    _ = (Real.pi : ℂ)⁻¹ * ∫ z, ∫ t in Ioc a b, k t z := by rw [integral_integral_swap ik]
    _ = _ := by
        simp only [eq]


abbrev Line := (ℂ → ℂ) → ℂ
/-- Finite concatenations. Each piece has its own continuous extensions of
position and velocity (one can extend constantly past either endpoint). -/
inductive Walk : ℂ → ℂ → Set ℂ → Line → Prop
| arc {x v : ℝ → ℂ} {a b : ℝ} (h : Arc x v a b) (cx : Continuous x) (cv : Continuous v) :
    Walk (x a) (x b) (x '' Icc a b) (fun f => ∫ t in a..b, f (x t) * v t)
| join {p q r S T A B} : Walk p q S A → Walk q r T B →
    Walk p r (S ∪ T) (fun f => A f + B f)

variable {p q : ℂ} {S U D : Set ℂ} {A : Line}

def pole (L : Line) (w : ℂ) := L (fun z => (z - w)⁻¹)
def turns (L : Line) (w : ℂ) := pole L w / (2 * Real.pi * I)
def winding (L : Line) (w : ℂ) := (turns L w).re
def inside (T : Set ℂ) (L : Line) := {w | w ∉ T ∧ winding L w ≠ 0}

lemma arcPole (x v : ℝ → ℂ) (a b : ℝ) :
    pole (fun f => ∫ t in a..b, f (x t) * v t) = arcInt x v a b := by
  funext w
  simp only [pole, arcInt, div_eq_mul_inv, mul_comm]

lemma Walk.trace (h : Walk p q S A) :
    p ∈ S ∧ q ∈ S ∧ IsCompact S ∧ volume S = 0 := by
  induction h with
  | arc h _ _ =>
    exact ⟨⟨_, left_mem_Icc.mpr h.le, rfl⟩, ⟨_, right_mem_Icc.mpr h.le, rfl⟩,
      h.isCompact, Green.null h⟩
  | join _ _ l r =>
    exact ⟨Or.inl l.1, Or.inr r.2.1, l.2.2.1.union r.2.2.1, measure_union_null l.2.2.2 r.2.2.2⟩

lemma Walk.eqOn (h : Walk p q S A) {f g : ℂ → ℂ} (e : EqOn f g S) : A f = A g := by
  induction h with
  | arc h _ _ =>
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le h.le]
    exact fun t ht => congrArg (· * _) (e ⟨t,ht,rfl⟩)
  | join _ _ l r => exact congrArg₂ (· + ·) (l (e.mono subset_union_left)) (r (e.mono subset_union_right))

lemma Walk.poles (h : Walk p q S A) {w : ℂ} (hw : w ∉ S) :
    ContinuousAt (pole A) w ∧ exp (pole A w) = (q - w) / (p - w) := by
  induction h with
  | arc h _ _ => rw [arcPole]; exact ⟨h.continuousAt hw, h.exp hw⟩
  | @join p q r S T A B h k l m =>
    obtain ⟨cl, el⟩ := l (fun t => hw (.inl t))
    obtain ⟨cm, em⟩ := m (fun t => hw (.inr t))
    have nq : q - w ≠ 0 := sub_ne_zero.mpr fun e => hw (e ▸ Or.inl h.trace.2.1)
    refine ⟨cl.add cm, ?_⟩
    change exp (pole A w + pole B w) = _
    rw [exp_add, el, em]
    field_simp

lemma Walk.far (h : Walk p q S A) {w : ℂ} (hw : ∀ z ∈ S, ‖z‖ < ‖w‖) :
    pole A w = log ((-w)⁻¹ * (q - w)) - log ((-w)⁻¹ * (p - w)) := by
  induction h with
  | @arc x v a b h _ _ =>
    rw [arcPole]
    have wn := (norm_pos_iff.mp ((norm_nonneg _).trans_lt (hw _ ⟨a,left_mem_Icc.mpr h.le,rfl⟩)))
    apply h.primitive (inv_ne_zero (neg_ne_zero.mpr wn))
    intro t ht
    have he : (-w)⁻¹ * (x t - w) = 1 - x t / w := by field_simp; ring
    rw [he]
    left
    rw [sub_re, one_re]
    exact sub_pos.mpr ((re_le_norm _).trans_lt (by
      rw [norm_div, div_lt_one (norm_pos_iff.mpr wn)]
      exact hw _ ⟨t, ht, rfl⟩))
  | @join p q r S T A B _ _ l m =>
    change pole A w + pole B w = _
    rw [l (fun z hz => hw z (.inl hz)), m (fun z hz => hw z (.inr hz))]
    ring

lemma Walk.integer (h : Walk p p S A) {w : ℂ} (hw : w ∉ S) : ∃ n : ℤ, turns A w = n := by
  apply int_of_exp
  rw [(h.poles hw).2, div_self (sub_ne_zero.mpr (fun e : p = w => hw (e ▸ h.trace.1)))]

lemma Walk.compact (h : Walk p p S A) : IsCompact (S ∪ inside S A) := by
  obtain ⟨R,hR⟩ := h.trace.2.2.1.isBounded.exists_norm_le
  apply (isCompact_closedBall (0:ℂ) R).of_isClosed_subset
  · apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro w hw
    have hw' : w ∉ S := fun e => hw (.inl e)
    have he : ∀ᶠ z in 𝓝 w, z ∉ S := h.trace.2.2.1.isClosed.isOpen_compl.mem_nhds hw'
    have hl := locally_const (N := turns A) ((h.poles hw').1.div_const _)
      (he.mono fun _ hz => h.integer hz)
    filter_upwards [hl,he] with z ez hz
    rintro (hs|hi)
    · exact hz hs
    · exact hw (.inr ⟨hw', by unfold winding; rw [← ez]; exact hi.2⟩)
  · intro w hw
    rw [mem_closedBall, dist_zero_right]
    by_contra! e
    rcases hw with hw|hw
    · exact (hR _ hw).not_gt e
    · exact hw.2 (by simp [winding, turns, h.far (w := w) (fun z hz => (hR z hz).trans_lt e)])

lemma Walk.formula (h : Walk p q S A) {f : ℂ → ℂ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) :
    Integrable (fun z => dbar f z * pole A z) ∧
    A f = (Real.pi : ℂ)⁻¹ * ∫ z, dbar f z * pole A z := by
  induction h with
  | arc h cx cv => rw [arcPole]; exact arcFormula h cx cv hf hc
  | @join p q r S T A B _ _ l m =>
    change Integrable (fun z => dbar f z * (pole A z + pole B z)) ∧
      A f + B f = _ * ∫ z, dbar f z * (pole A z + pole B z)
    simp only [mul_add]
    exact ⟨l.1.add m.1, by rw [integral_add l.1 m.1, mul_add, l.2, m.2]⟩


def form (P Q : ℂ → ℝ) (z : ℂ) : ℂ := P z - I * Q z
def curl (P Q : ℂ → ℝ) (z : ℂ) := fderiv ℝ Q z 1 - fderiv ℝ P z I

lemma component {P Q : ℂ → ℝ} {z : ℂ} (hP : DifferentiableAt ℝ P z)
    (hQ : DifferentiableAt ℝ Q z) :
    (2 * I * dbar (form P Q) z).re = curl P Q z := by
  have hd := (ofRealCLM.hasFDerivAt.comp z hP.hasFDerivAt).sub
    ((ofRealCLM.hasFDerivAt.comp z hQ.hasFDerivAt).const_mul I)
  unfold dbar
  change (2 * I * ((fderiv ℝ ((ofRealCLM ∘ P) - fun x => I * (ofRealCLM ∘ Q) x) z 1 +
    I * fderiv ℝ ((ofRealCLM ∘ P) - fun x => I * (ofRealCLM ∘ Q) x) z I) / 2)).re = _
  rw [hd.fderiv]
  simp [curl, mul_re, mul_im]; ring

/-- The real part of the integral of (P-iQ) dz is the work. -/
theorem green (h : Walk p p S A) (hu : IsOpen U) (hs : S ⊆ U) (hi : inside S A ⊆ U)
    {P Q : ℂ → ℝ} (hP : ContDiffOn ℝ 1 P U) (hQ : ContDiffOn ℝ 1 Q U) :
    (A (form P Q)).re = ∫ z in inside S A, winding A z * curl P Q z := by
  have hf : ContDiffOn ℝ 1 (form P Q) U :=
    (ofRealCLM.contDiff.comp_contDiffOn hP).sub
      (contDiffOn_const.mul (ofRealCLM.contDiff.comp_contDiffOn hQ))
  obtain ⟨g,V,hV,hKV,_,eq,hg,hc⟩ := cutoff hu hf h.compact (union_subset hs hi)
  have hm : MeasurableSet (inside S A) := by
    have e : inside S A = (S ∪ inside S A) \ S := by
      ext z
      simp only [inside, mem_ofPred_eq, Set.mem_sdiff, mem_union]
      tauto
    rw [e]
    exact h.compact.measurableSet.diff h.trace.2.2.1.measurableSet
  obtain ⟨i,r⟩ := h.formula hg hc
  rw [← h.eqOn (eq.mono (subset_union_left.trans hKV)), r, ← integral_const_mul,
    ← integral_indicator hm]
  refine (integral_re (i.const_mul (Real.pi : ℂ)⁻¹)).symm.trans (integral_congr_ae ?_)
  filter_upwards [show ∀ᵐ z ∂volume, z ∉ S from ae_iff.mpr (by simpa using h.trace.2.2.2)] with z hz
  obtain ⟨n,hn⟩ := h.integer hz
  have hp : pole A z = (winding A z : ℂ) * (2 * Real.pi * I) := by
    have hn' : (winding A z : ℂ) = n := by simp [winding, hn]
    rw [hn', ← hn, turns, div_mul_cancel₀]
    exact mul_ne_zero (by exact_mod_cast (show (2:ℝ) * Real.pi ≠ 0 by positivity)) I_ne_zero
  change ((Real.pi : ℂ)⁻¹ * (dbar g z * pole A z)).re = _
  have π0 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [hp, show (Real.pi : ℂ)⁻¹ * (dbar g z * (winding A z * (2 * Real.pi * I))) =
    winding A z * (2 * I * dbar g z) by field_simp, re_ofReal_mul]
  by_cases e : winding A z = 0
  · simp [inside,e]
  have hz' : z ∈ inside S A := ⟨hz,e⟩
  have ef : g =ᶠ[𝓝 z] form P Q := mem_of_superset (hV.mem_nhds (hKV (.inr hz'))) (fun _ t => eq t)
  rw [indicator_of_mem hz', show dbar g z = dbar (form P Q) z by unfold dbar; rw [ef.fderiv_eq],
    component ((hP.contDiffAt (hu.mem_nhds (hi hz'))).differentiableAt one_ne_zero)
      ((hQ.contDiffAt (hu.mem_nhds (hi hz'))).differentiableAt one_ne_zero)]

structure Border (D S : Set ℂ) (A : Line) : Prop where
  opened : IsOpen D
  bounded : Bornology.IsBounded D
  edge : frontier D = S
  once : ∀ z ∈ D, winding A z = 1
  outside : ∀ z ∉ D, z ∉ S → winding A z = 0

lemma region (h : Walk p p S A) (hd : Border D S A) (hu : IsOpen U) (hs : S ⊆ U)
    (hi : D ⊆ U) {P Q : ℂ → ℝ} (hP : ContDiffOn ℝ 1 P U) (hQ : ContDiffOn ℝ 1 Q U) :
    (A (form P Q)).re = ∫ z in D, curl P Q z := by
  have e : inside S A = D := by
    ext z
    constructor
    · exact fun hz => by_contra fun hn => hz.2 (hd.outside z hn hz.1)
    · intro hz
      refine ⟨?_, by rw [hd.once z hz]; exact one_ne_zero⟩
      rw [← hd.edge, frontier, hd.opened.interior_eq]
      exact fun t => t.2 hz
  rw [green h hu hs (e.symm ▸ hi : inside S A ⊆ U) hP hQ, e]
  exact setIntegral_congr_fun hd.opened.measurableSet fun z hz => by rw [hd.once z hz, one_mul]

def areaForm := form (fun z => -z.im / 2) (fun z => z.re / 2)

lemma area (h : Walk p p S A) (hd : Border D S A) :
    (A areaForm).re = volume.real D := by
  unfold areaForm
  let P : ℂ →L[ℝ] ℝ := (2 : ℝ)⁻¹ • -imCLM
  let Q : ℂ →L[ℝ] ℝ := (2 : ℝ)⁻¹ • reCLM
  have ep : (fun z : ℂ => -z.im / 2) = ⇑P := by funext z; simp [P,div_eq_inv_mul]
  have eq : (fun z : ℂ => z.re / 2) = ⇑Q := by funext z; simp [Q,div_eq_inv_mul]
  rw [ep,eq,region h hd isOpen_univ (subset_univ _) (subset_univ _)
    P.contDiff.contDiffOn Q.contDiff.contDiffOn]
  have e : curl P Q = fun _ => 1 := by
    funext z
    unfold curl
    rw [P.hasFDerivAt.fderiv,Q.hasFDerivAt.fderiv]
    norm_num [P,Q]
  simp [e]

theorem certificate (h : Walk p p S A) (hu : IsOpen U) (hs : S ⊆ U)
    {P Q : ℂ → ℝ} (hP : ContDiffOn ℝ 1 P U) (hQ : ContDiffOn ℝ 1 Q U) :
    (inside S A ⊆ U → (A (form P Q)).re = ∫ z in inside S A, winding A z * curl P Q z) ∧
    (∀ D, Border D S A → D ⊆ U →
      (A (form P Q)).re = ∫ z in D, curl P Q z ∧ (A areaForm).re = volume.real D) :=
  ⟨fun hi => green h hu hs hi hP hQ, fun _ hd hi => ⟨region h hd hu hs hi hP hQ, area h hd⟩⟩

end
end Arche.Lessons.Astra.AnaFlux2.Green
