import Mathlib

open MeasureTheory Measure Metric Set Filter Topology BoxIntegral
open scoped ENNReal
noncomputable section
namespace Arche.Lessons.LebesgueMeasure.ChangeOfVariables

variable {n : ℕ}
variable (e : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ))

def D (x : (Fin n → ℝ)) := fderiv ℝ (⇑e) x
def J (x : (Fin n → ℝ)) := |(D e x).det|
def Smooth := ContDiffOn ℝ 1 (⇑e) e.source

lemma deriv (h : Smooth e) {x : (Fin n → ℝ)} (hx : x ∈ e.source) :
    HasFDerivAt e (D e x) x ∧ ContinuousAt (D e) x := by
  have hc := ContDiffOn.contDiffAt h (e.open_source.mem_nhds hx)
  exact ⟨(hc.differentiableAt one_ne_zero).hasFDerivAt, hc.continuousAt_fderiv one_ne_zero⟩

lemma cj (h : Smooth e) {x : (Fin n → ℝ)} (hx : x ∈ e.source) : ContinuousAt (J e) x :=
  (ContinuousLinearMap.continuous_det.continuousAt.comp (deriv e h hx).2).abs

lemma chain (h : Smooth e) (g : Smooth e.symm) {x : (Fin n → ℝ)} (hx : x ∈ e.source) :
    (D e.symm (e x)).comp (D e x) = ContinuousLinearMap.id ℝ (Fin n → ℝ) := by
  apply HasFDerivAt.unique _ (hasFDerivAt_id x)
  exact ((deriv e.symm g (e.map_source hx)).1.comp x (deriv e h hx).1).congr_of_eventuallyEq
    ((e.open_source.eventually_mem hx).mono fun y hy => (e.left_inv hy).symm)

lemma jac (h : Smooth e) (g : Smooth e.symm) {x : (Fin n → ℝ)} (hx : x ∈ e.source) :
    J e.symm (e x) * J e x = 1 := by
  have eq := congrArg (fun A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) => A.det) (chain e h g hx)
  change LinearMap.det ((D e.symm (e x)).toLinearMap.comp (D e x).toLinearMap) =
    LinearMap.det LinearMap.id at eq
  rw [LinearMap.det_comp, LinearMap.det_id] at eq
  unfold J
  rw [← abs_mul, show (D e.symm (e x)).det * (D e x).det = 1 from eq, abs_one]

set_option maxHeartbeats 600000 in
lemma near (h : Smooth e) (g : Smooth e.symm) {z : (Fin n → ℝ)} (hz : z ∈ e.source)
    {c : ℝ} (hc : 1 < c) : ∃ U ∈ 𝓝 z, ∀ a ∈ U, ∀ x ∈ U,
      ‖(D e.symm (e a)).comp (D e x)‖ ≤ c ∧ J e a ≤ c * J e x := by
  have hp : 0 < J e z := lt_of_le_of_ne (abs_nonneg _) fun eq => by
    have H := jac e h g hz
    rw [← eq, mul_zero] at H
    exact zero_ne_one H
  have hi : ContinuousAt (fun p : (Fin n → ℝ) × (Fin n → ℝ) => D e.symm (e p.1)) (z,z) :=
    by
      have H : ContinuousAt (fun p : (Fin n → ℝ) × (Fin n → ℝ) => e p.1) (z,z) :=
        (e.continuousAt hz).comp (f := Prod.fst) continuousAt_fst
      exact (deriv e.symm g (e.map_source hz)).2.comp (f := fun p : (Fin n → ℝ) × (Fin n → ℝ) => e p.1) H
  have hd : ContinuousAt (fun p : (Fin n → ℝ) × (Fin n → ℝ) => D e p.2) (z,z) :=
    (deriv e h hz).2.comp continuousAt_snd
  have m : ∀ᶠ p : (Fin n → ℝ) × (Fin n → ℝ) in 𝓝 (z,z), ‖(D e.symm (e p.1)).comp (D e p.2)‖ < c :=
    (hi.clm_comp hd).norm.eventually (gt_mem_nhds (by
      dsimp only; rw [chain e h g hz]; exact ContinuousLinearMap.norm_id_le.trans_lt hc))
  have j : ∀ᶠ p : (Fin n → ℝ) × (Fin n → ℝ) in 𝓝 (z,z), J e p.1 < c * J e p.2 :=
    by
      have l : ContinuousAt (fun p : (Fin n → ℝ) × (Fin n → ℝ) => J e p.1) (z,z) :=
        (cj e h hz).tendsto.comp (continuousAt_fst (p := (z,z))).tendsto
      have u : ContinuousAt (fun p : (Fin n → ℝ) × (Fin n → ℝ) => c * J e p.2) (z,z) :=
        continuousAt_const.mul ((cj e h hz).tendsto.comp (continuousAt_snd (p := (z,z))).tendsto)
      exact l.eventually_lt u (lt_mul_of_one_lt_left hp hc)
  obtain ⟨u, hu, v, hv, sub⟩ := mem_nhds_prod_iff.mp (m.and j)
  refine ⟨u ∩ v, inter_mem hu hv, fun a ha x hx => ?_⟩
  have H := sub (show (a,x) ∈ u ×ˢ v from ⟨ha.1,hx.2⟩)
  exact ⟨H.1.le, H.2.le⟩

def w (x : Fin n → ℝ) := ENNReal.ofReal (J e x)
def ν := volume.withDensity (w e)

lemma cube (h : Smooth e) (g : Smooth e.symm) {c : ℝ} (hc : 1 < c)
    (B : Box (Fin n)) (a : Fin n → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (eq : Box.Icc B = closedBall a r) (sub : Box.Icc B ⊆ e.source)
    (bd : ∀ x ∈ Box.Icc B, ‖(D e.symm (e a)).comp (D e x)‖ ≤ c ∧ J e a ≤ c * J e x) :
    volume (e '' Box.Icc B) ≤ ENNReal.ofReal (c ^ n * c) * ν e B := by
  have ha := sub (eq.symm ▸ mem_closedBall_self hr)
  let A := D e a
  let L := D e.symm (e a)
  have inv : A.comp L = ContinuousLinearMap.id ℝ (Fin n → ℝ) := by
    have H := chain e.symm g h (e.map_source ha)
    rw [e.left_inv ha] at H
    exact H
  have df (x) (hx : x ∈ Box.Icc B) :
      HasFDerivAt (L ∘ e) (L.comp (D e x)) x :=
    L.hasFDerivAt.comp x (deriv e h (sub hx)).1
  have incl : e '' Box.Icc B ⊆ A '' closedBall (L (e a)) (c*r) := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨L (e x), ?_, DFunLike.congr_fun inv (e x)⟩
    rw [mem_closedBall, dist_eq_norm]
    have m := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun y hy => (df y hy).differentiableAt)
      (fun y hy => by rw [(df y hy).fderiv]; exact (bd y hy).1)
      (show Convex ℝ (Box.Icc B) by rw [eq]; exact convex_closedBall _ _)
      (eq.symm ▸ mem_closedBall_self hr) hx
    rw [eq, mem_closedBall, dist_eq_norm] at hx
    exact m.trans (mul_le_mul_of_nonneg_left hx (by linarith))
  have cp : 0 < c := by linarith
  have int : w e a * volume (B : Set (Fin n → ℝ)) ≤ ENNReal.ofReal c * ν e B := by
    rw [ν, withDensity_apply _ B.measurableSet_coe,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← setLIntegral_const]
    apply setLIntegral_mono' B.measurableSet_coe
    intro x hx
    exact (ENNReal.ofReal_le_ofReal (bd x (B.coe_subset_Icc hx)).2).trans_eq
      (ENNReal.ofReal_mul cp.le)
  refine (measure_mono incl).trans ?_
  rw [volume.addHaar_image_continuousLinearMap, volume.addHaar_closedBall_mul_of_pos _ cp,
    ← volume.addHaar_closedBall_center a, ← eq, ← measure_congr B.coe_ae_eq_Icc,
    Module.finrank_pi, Fintype.card_fin, ENNReal.ofReal_mul (pow_nonneg cp.le n)]
  change w e a * _ ≤ _
  rw [mul_left_comm, mul_assoc]
  exact mul_le_mul_right int _

open Prepartition

lemma dyadic (h : Smooth e) (g : Smooth e.symm) {c : ℝ} (hc : 1 < c)
    {K O : Set (Fin n → ℝ)} (hk : IsCompact K) (ko : K ⊆ O) (ho : IsOpen O)
    (os : O ⊆ e.source) (I : Box (Fin n)) {d : ℝ} (hd : 0 < d)
    (side : ∀ i, I.upper i - I.lower i = d) :
    volume (e '' (K ∩ ↑I)) ≤ ENNReal.ofReal (c ^ n * c) * (ν e).restrict O I := by
  let μ := (ν e).restrict O
  let P := fun B : Box (Fin n) => volume (e '' (K ∩ ↑B)) ≤ ENNReal.ofReal (c ^ n * c) * μ B
  apply Box.subbox_induction_on (p := P) I
  · intro B _ ih
    let π := splitCenter B
    have cover : (↑B : Set (Fin n → ℝ)) = ⋃ b ∈ π.boxes, (↑b : Set (Fin n → ℝ)) :=
      (isPartition_splitCenter B).iUnion_eq.symm.trans π.iUnion_def
    unfold P
    rw [cover, inter_iUnion, image_iUnion, measure_biUnion_finset
      (f := fun b : Box (Fin n) => (↑b : Set (Fin n → ℝ)))
      π.pairwiseDisjoint (fun b _ => b.measurableSet_coe), Finset.mul_sum]
    simp only [inter_iUnion, image_iUnion]
    exact (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun b hb => ih b hb)
  intro z _
  by_cases hz : z ∈ K
  · obtain ⟨U, hu, bd⟩ := near e h g (os (ko hz)) hc
    refine ⟨U ∩ O, mem_nhdsWithin_of_mem_nhds (inter_mem hu (ho.mem_nhds (ko hz))),
      fun B _ m _ sub len => ?_⟩
    let a := fun i => (B.lower i + B.upper i) / 2
    let r := (d / 2^m) / 2
    have hr : 0 ≤ r := by unfold r; positivity
    have eq : Box.Icc B = closedBall a r := by
      rw [B.Icc_eq_pi, closedBall_pi _ hr]
      congr 1
      funext i
      rw [Real.closedBall_eq_Icc]
      have hi := len i
      rw [side] at hi
      dsimp [a, r]
      congr 1 <;> linarith
    have ha : a ∈ Box.Icc B := eq.symm ▸ mem_closedBall_self hr
    have bo : Box.Icc B ⊆ O := sub.trans inter_subset_right
    unfold P μ
    rw [restrict_apply B.measurableSet_coe, inter_eq_left.mpr (B.coe_subset_Icc.trans bo)]
    exact (measure_mono (image_mono (inter_subset_right.trans B.coe_subset_Icc))).trans
      (cube e h g hc B a hr eq (bo.trans os) (fun x hx => bd a (sub ha).1 x (sub hx).1))
  refine ⟨Kᶜ, mem_nhdsWithin_of_mem_nhds (hk.isClosed.isOpen_compl.mem_nhds hz),
    fun B _ _ _ sub _ => ?_⟩
  have empty : K ∩ (↑B : Set (Fin n → ℝ)) = ∅ :=
    eq_empty_of_forall_notMem fun _ hx => sub (B.coe_subset_Icc hx.2) hx.1
  simp [P, empty]

lemma outer (h : Smooth e) (g : Smooth e.symm)
    {K O : Set (Fin n → ℝ)} (hk : IsCompact K) (ko : K ⊆ O) (ho : IsOpen O)
    (os : O ⊆ e.source) : volume (e '' K) ≤ ν e O := by
  obtain ⟨r, hr, kr⟩ := hk.isBounded.subset_ball_lt 0 0
  let I : Box (Fin n) := ⟨fun _ => -r, fun _ => r, fun _ => by linarith⟩
  have ki : K ⊆ (I : Set (Fin n → ℝ)) := by
    intro x hx
    have H := kr hx
    rw [ball_pi _ hr] at H
    intro i
    have hi := H i (mem_univ i)
    dsimp only at hi
    rw [Real.ball_eq_Ioo, Pi.zero_apply, zero_sub, zero_add] at hi
    exact ⟨hi.1,hi.2.le⟩
  by_cases inf : ν e O = ∞
  · rw [inf]; exact le_top
  have lim : Tendsto (fun c : ℝ => ENNReal.ofReal (c ^ n * c) * ν e O) (𝓝[>] 1) (𝓝 (ν e O)) := by
    have co : Continuous (fun c : ℝ => ENNReal.ofReal (c ^ n * c) * ν e O) :=
      (ENNReal.continuous_mul_const inf).comp (ENNReal.continuous_ofReal.comp
        ((continuous_id.pow n).mul continuous_id))
    simpa using co.continuousWithinAt (x := 1) (s := Ioi 1) |>.tendsto
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with c hc
  have H := dyadic e h g hc hk ko ho os I (show 0 < r - -r by linarith) (fun _ => rfl)
  rw [inter_eq_left.mpr ki, restrict_apply I.measurableSet_coe] at H
  exact H.trans (mul_le_mul_right (measure_mono inter_subset_right) _)

lemma compact (h : Smooth e) (g : Smooth e.symm) {K : Set (Fin n → ℝ)}
    (hk : IsCompact K) (ks : K ⊆ e.source) : volume (e '' K) ≤ ν e K := by
  obtain ⟨L, hl, kl, ls⟩ := exists_compact_between hk e.open_source ks
  have ji : IntegrableOn (J e) L volume :=
    ContinuousOn.integrableOn_compact hl fun _ hx => (cj e h (ls hx)).continuousWithinAt
  have fin : IsFiniteMeasure ((ν e).restrict L) := by
    apply isFiniteMeasure_restrict.mpr
    rw [ν, withDensity_apply _ hl.measurableSet]
    simpa [w, J, ← ofReal_norm] using ji.hasFiniteIntegral.ne
  rw [← restrict_eq_self (μ := ν e) (kl.trans interior_subset),
    K.measure_eq_iInf_isOpen ((ν e).restrict L)]
  refine le_iInf fun U => le_iInf fun ku => le_iInf fun hu => ?_
  rw [restrict_apply hu.measurableSet]
  exact (outer e h g hk (subset_inter ku kl) (hu.inter isOpen_interior)
    (inter_subset_right.trans (interior_subset.trans ls))).trans
      (measure_mono (inter_subset_inter_right _ interior_subset))

def src := (ν e).restrict e.source
def dst := (volume : Measure (Fin n → ℝ)).restrict e.target

lemma ae_e : AEMeasurable e (src e) :=
  e.continuousOn.aemeasurable e.open_source.measurableSet

lemma comparison (h : Smooth e) (g : Smooth e.symm) :
    dst e ≤ (src e).map e := by
  refine Measure.le_iff.mpr fun S hs => ?_
  rw [dst, restrict_apply hs, map_apply_of_aemeasurable (ae_e e) hs,
    (hs.inter e.open_target.measurableSet).measure_eq_iSup_isCompact]
  refine iSup_le fun K => iSup_le fun ks => iSup_le fun hk => ?_
  have kt : K ⊆ e.target := ks.trans inter_subset_right
  have ki := hk.image_of_continuousOn (e.symm.continuousOn.mono kt)
  have ss : e.symm '' K ⊆ e.source := image_subset_iff.mpr fun _ hy => e.map_target (kt hy)
  have eq : e '' (e.symm '' K) = K := by
    rw [image_image]
    exact EqOn.image_eq_self fun y hy => e.right_inv (kt hy)
  calc
    volume K = volume (e '' (e.symm '' K)) := congrArg volume eq.symm
    _ ≤ ν e (e.symm '' K) := compact e h g ki ss
    _ = src e (e.symm '' K) := (restrict_eq_self (μ := ν e) ss).symm
    _ ≤ src e (e ⁻¹' S) := measure_mono (image_subset_iff.mpr fun y hy => by
      change e (e.symm y) ∈ S
      rw [e.right_inv (kt hy)]; exact (ks hy).1)

lemma wm (h : Smooth e) {μ : Measure (Fin n → ℝ)} :
    AEMeasurable (w e) (μ.restrict e.source) :=
  ContinuousOn.aemeasurable (fun _ hx =>
    (ENNReal.continuous_ofReal.continuousAt.comp (cj e h hx)).continuousWithinAt)
    e.open_source.measurableSet

lemma transfer (h : Smooth e) {f : (Fin n → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y, f y ∂(src e).map e) = ∫⁻ x in e.source, w e x * f (e x) := by
  rw [lintegral_map' hf.aemeasurable (ae_e e), src, ν,
    restrict_withDensity e.open_source.measurableSet,
    lintegral_withDensity_eq_lintegral_mul₀ (g := fun x => f (e x)) (wm e h)
      (hf.comp_aemeasurable (e.continuousOn.aemeasurable e.open_source.measurableSet))]
  rfl

lemma equality (h : Smooth e) (g : Smooth e.symm)
    {f : (Fin n → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y, f y ∂dst e) = ∫⁻ y, f y ∂(src e).map e := by
  apply le_antisymm (lintegral_mono' (comparison e h g) le_rfl)
  rw [transfer e h hf]
  let F := fun x => w e x * f (e x)
  let m := (src e.symm).map e.symm
  have ae : ∀ᵐ x ∂m, x ∈ e.source := by
    apply (ae_map_iff (ae_e e.symm) e.open_source.measurableSet).mpr
    filter_upwards [ae_restrict_mem e.open_target.measurableSet] with y hy using e.map_target hy
  have fm : AEMeasurable F m := by
    rw [← restrict_eq_self_of_ae_mem ae]
    exact (wm e h).mul (hf.comp_aemeasurable (e.continuousOn.aemeasurable
      e.open_source.measurableSet))
  calc
    _ ≤ ∫⁻ x, F x ∂m := lintegral_mono' (comparison e.symm g h) le_rfl
    _ = ∫⁻ y, F (e.symm y) ∂src e.symm := lintegral_map' fm (ae_e e.symm)
    _ = _ := by
      have comp : AEMeasurable (fun y => F (e.symm y)) (dst e) := by
        have em : AEMeasurable e.symm (dst e) :=
          e.symm.continuousOn.aemeasurable e.open_target.measurableSet
        have mem : ∀ᵐ x ∂(dst e).map e.symm, x ∈ e.source := by
          apply (ae_map_iff em e.open_source.measurableSet).mpr
          filter_upwards [ae_restrict_mem e.open_target.measurableSet] with y hy using e.map_target hy
        refine AEMeasurable.comp_aemeasurable (g := F) ?_ em
        rw [← restrict_eq_self_of_ae_mem mem]
        exact (wm e h).mul (hf.comp_aemeasurable (e.continuousOn.aemeasurable
          e.open_source.measurableSet))
      rw [src, ν, restrict_withDensity e.symm.open_source.measurableSet,
        lintegral_withDensity_eq_lintegral_mul₀ (wm e.symm g) comp]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem e.open_target.measurableSet] with y hy
      simp only [Pi.mul_apply, F, w, e.right_inv hy, ← mul_assoc,
        ← ENNReal.ofReal_mul (show 0 ≤ J e.symm y from abs_nonneg _),
        mul_comm (J e.symm y), show J e (e.symm y) * J e.symm y = 1 from jac e.symm g h hy, ENNReal.ofReal_one, one_mul]

lemma push (h : Smooth e) (g : Smooth e.symm) : dst e = (src e).map e := by
  ext S hs
  simpa only [lintegral_indicator_one hs] using
    equality e h g (measurable_one.indicator hs)

/-- ana.lebesgue.change-of-variables.proof. A Borel function on the target
is represented by its measurable extension by zero. -/
theorem nonnegative (h : Smooth e) (g : Smooth e.symm)
    (f : (Fin n → ℝ) → ℝ≥0∞) (hf : Measurable (e.target.indicator f)) :
    (∫⁻ y in e.target, f y) = ∫⁻ x in e.source, ENNReal.ofReal (J e x) * f (e x) := by
  have H := (equality e h g hf).trans (transfer e h hf)
  refine Eq.trans ?_ (H.trans ?_)
  · apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem e.open_target.measurableSet] with y hy
    rw [indicator_of_mem hy]
  · apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem e.open_source.measurableSet] with x hx
    rw [indicator_of_mem (e.map_source hx)]
    rfl

lemma signed (h : Smooth e) (g : Smooth e.symm)
    {f : (Fin n → ℝ) → ℝ} (hf : Integrable f (dst e)) :
    (∫ y, f y ∂dst e) = ∫ x, f (e x) ∂src e := by
  rw [push e h g] at hf ⊢
  have hi := (integrable_map_measure hf.aestronglyMeasurable (ae_e e)).mp hf
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part (f := fun x => f (e x)) hi,
    lintegral_map' (f := fun y => ENNReal.ofReal (f y)) hf.aemeasurable.ennreal_ofReal (ae_e e),
    lintegral_map' (f := fun y => ENNReal.ofReal (-f y)) hf.neg.aemeasurable.ennreal_ofReal (ae_e e)]

/-- ana.lebesgue.change-of-variables.proof. Apply the two signed formulas
to real and imaginary parts, then put the density into the integrand. -/
theorem complex (h : Smooth e) (g : Smooth e.symm)
    {f : (Fin n → ℝ) → ℂ} (hf : IntegrableOn f e.target volume) :
    IntegrableOn (fun x => J e x • f (e x)) e.source volume ∧
    (∫ y in e.target, f y) = ∫ x in e.source, J e x • f (e x) := by
  have hi : Integrable f (dst e) := hf
  have hm := hi
  rw [push e h g] at hm
  have hc := (integrable_map_measure hm.aestronglyMeasurable (ae_e e)).mp hm
  have eq : (∫ y, f y ∂dst e) = ∫ x, (f ∘ e) x ∂src e := by
    apply Complex.ext
    · change RCLike.re (∫ y, f y ∂dst e) = RCLike.re (∫ x, (f ∘ e) x ∂src e)
      rw [← integral_re hi, ← integral_re hc]
      exact signed e h g hi.re
    · change RCLike.im (∫ y, f y ∂dst e) = RCLike.im (∫ x, (f ∘ e) x ∂src e)
      rw [← integral_im hi, ← integral_im hc]
      exact signed e h g hi.im
  have fin : ∀ᵐ x ∂(volume.restrict e.source), w e x < ∞ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [src, ν, restrict_withDensity e.open_source.measurableSet] at eq hc
  rw [integrable_withDensity_iff_integrable_smul₀' (wm e h) fin] at hc
  rw [integral_withDensity_eq_integral_toReal_smul₀ (wm e h) fin] at eq
  have real (x) : (w e x).toReal = J e x := ENNReal.toReal_ofReal (abs_nonneg _)
  simp only [real, Function.comp_apply] at eq hc
  exact ⟨hc, eq⟩

end Arche.Lessons.LebesgueMeasure.ChangeOfVariables
