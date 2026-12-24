import Mathlib
import Arche.Lessons.Packing.Density
import Arche.Lessons.Packing.MinkowskiHlawka

noncomputable section
open Set Metric MeasureTheory Filter Topology Real
open scoped RealInnerProductSpace
namespace Arche.Lessons.Packing.Hexagonal
open Density
abbrev E := Space 2
def ρ := 2/√3
lemma rp : 0 < ρ := by unfold ρ; positivity
lemma rs : ρ^2 = 4/3 := by unfold ρ; rw [div_pow,sq_sqrt (by norm_num)]; norm_num

-- The two strict caps cannot overlap, even at the outer circumference.
lemma unique {x p q r : E} (hp : dist x p ≤ ρ) (hq : dist x q < dist x p)
    (hr : dist x r < dist x p) (hpq : 2 ≤ dist p q) (hpr : 2 ≤ dist p r)
    (hqr : 2 ≤ dist q r) : False := by
  let a := x-p
  let b := x-q
  let c := x-r
  have ha : ‖a‖ ≤ ρ := by rwa [← dist_eq_norm]
  have hb : ‖b‖ < ρ := by rw [← dist_eq_norm]; exact hq.trans_le hp
  have hc : ‖c‖ < ρ := by rw [← dist_eq_norm]; exact hr.trans_le hp
  -- The inner products of all three pairs of unit directions would be below cos 120°.
  let dir (u : E) := ‖u‖⁻¹ • u
  have length (u : E) : ‖dir u‖ ≤ 1 := by
    by_cases h : u = 0
    · simp [dir,h]
    · simp [dir,norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
  have angle (u v : E) (hu : ‖u‖ ≤ ρ) (hv : ‖v‖ < ρ) (hd : 2 ≤ ‖u-v‖) :
      2 * ⟪dir u,dir v⟫ < -1 := by
    have H := pow_le_pow_left₀ (by norm_num) hd 2
    rw [norm_sub_sq_real] at H
    have hup : 0 < ‖u‖ := by
      by_contra! h
      rw [norm_le_zero_iff.mp h,zero_sub,norm_neg] at hd
      nlinarith [rs]
    have hvp : 0 < ‖v‖ := by
      by_contra! h
      rw [norm_le_zero_iff.mp h,sub_zero] at hd
      nlinarith [rs]
    unfold dir
    rw [real_inner_smul_left,real_inner_smul_right]
    field_simp
    nlinarith [rs,mul_le_mul hu hv.le hvp.le rp.le]
  have ab := angle a b ha hb (by rw [show a-b = q-p by unfold a b; abel, ← dist_eq_norm,dist_comm]; exact hpq)
  have ac := angle a c ha hc (by rw [show a-c = r-p by unfold a c; abel, ← dist_eq_norm,dist_comm]; exact hpr)
  have bc := angle b c hb.le hc (by rw [show b-c = r-q by unfold b c; abel, ← dist_eq_norm,dist_comm]; exact hqr)
  have H := sq_nonneg ‖dir a+dir b+dir c‖
  rw [norm_add_sq_real,norm_add_sq_real,inner_add_left] at H
  nlinarith [length a,length b,length c,norm_nonneg (dir a),norm_nonneg (dir b),norm_nonneg (dir c)]

-- t = 0 gives the sector of the arc, t = d its cap.
def slice (d t : ℝ) : Set ℂ := {z | ‖z‖ ≤ ρ ∧ ‖z‖*d < ρ*z.re ∧ t < z.re}
lemma measurable (d t : ℝ) : MeasurableSet (slice d t) := by
  unfold slice
  simp only [ofPred_and]
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
  · exact measurableSet_le (by fun_prop) (by fun_prop)
  · exact measurableSet_lt (by fun_prop) (by fun_prop)
  · exact measurableSet_lt (by fun_prop) (by fun_prop)

def ray (θ r : ℝ) := Complex.polarCoord.symm (r,θ)

lemma polar (d t : ℝ) : volume.real (slice d t) =
    ∫ θ in Ioo (-π) π, ∫ r in Ioi (0:ℝ), r * (slice d t).indicator (fun _ => (1:ℝ)) (ray θ r) := by
  let S := slice d t
  let F := S.indicator (fun _ => (1:ℝ))
  have hs : MeasurableSet S := measurable _ _
  have eq : volume.real S = ∫ z, F z := by
    unfold F
    rw [integral_indicator hs,setIntegral_const,smul_eq_mul,mul_one]
  rw [eq,← Complex.integral_comp_polarCoord_symm,show polarCoord.target = Ioi (0:ℝ) ×ˢ Ioo (-π) π from rfl,
    Measure.volume_eq_prod,← setIntegral_prod_swap,setIntegral_prod]
  · rfl
  · let T := {p : ℝ × ℝ | ray p.1 p.2 ∈ S}
    have ht : MeasurableSet T := by
      apply hs.preimage
      unfold ray
      simp only [Complex.polarCoord_symm_apply]
      fun_prop
    have int : IntegrableOn (fun p : ℝ × ℝ => p.2) (Icc (-π) π ×ˢ Icc 0 ρ)
        (volume.prod volume) :=
      continuous_snd.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have h : IntegrableOn (fun p : ℝ × ℝ => p.2) (T ∩ (Ioo (-π) π ×ˢ Ioi 0))
        (volume.prod volume) := by
      apply int.mono_set
      intro p hp
      have hh : ‖ray p.1 p.2‖ ≤ ρ := hp.1.1
      rw [ray,Complex.norm_polarCoord_symm,abs_of_pos hp.2.2] at hh
      exact ⟨Ioo_subset_Icc_self hp.2.1,hp.2.2.le,hh⟩
    convert (integrableOn_indicator_iff ht.nullMeasurableSet).mpr h using 2
    rename_i p
    change p.2 • F (ray p.1 p.2) = T.indicator (fun x => x.2) p
    by_cases hp : ray p.1 p.2 ∈ S
    · simp [F,indicator_of_mem hp,indicator_of_mem (show p ∈ T from hp)]
    · simp [F,indicator_of_notMem hp,indicator_of_notMem (show p ∉ T from hp)]

lemma raySlice {d t θ r : ℝ} (hd : 1 ≤ d) (hr : 0 < r) :
    ray θ r ∈ slice d t ↔ d < ρ*cos θ ∧ r ∈ Ioc (t/cos θ) ρ := by
  have hn : ‖ray θ r‖ = r := by rw [ray,Complex.norm_polarCoord_symm,abs_of_pos hr]
  have he : (ray θ r).re = r*cos θ := by simp [ray,-Complex.ofReal_cos]
  simp only [slice,mem_ofPred_eq,hn,he,mem_Ioc]
  rw [← mul_assoc, mul_comm ρ r, mul_assoc, mul_lt_mul_iff_right₀ hr]
  constructor
  · rintro ⟨hl,h,h'⟩
    have hc : 0 < cos θ := pos_of_mul_pos_right (by linarith : 0 < ρ*cos θ) rp.le
    exact ⟨h,(div_lt_iff₀ hc).mpr h',hl⟩
  · rintro ⟨h,h',hl⟩
    have hc : 0 < cos θ := pos_of_mul_pos_right (by linarith : 0 < ρ*cos θ) rp.le
    exact ⟨hl,h,(div_lt_iff₀ hc).mp h'⟩

lemma area {d t α : ℝ} (hd : 1 ≤ d) (ht : 0 ≤ t) (htd : t ≤ d)
    (ha : 0 ≤ α) (hb : α ≤ π/6) (he : d = ρ*cos α) :
    volume.real (slice d t) = ρ^2*α-t^2*tan α := by
  have hp := Real.pi_pos
  have hc (x : ℝ) (hx : x ∈ Icc (-α) α) : 0 < cos x :=
    cos_pos_of_mem_Ioo ⟨by linarith [hx.1],by linarith [hx.2]⟩
  let f (θ : ℝ) := ρ^2/2 - t^2/2 * (1/cos θ^2)
  rw [polar]
  trans ∫ θ in Ioo (-π) π, (Ioo (-α) α).indicator f θ
  · apply setIntegral_congr_fun measurableSet_Ioo
    intro θ hθ
    have iff : d < ρ*cos θ ↔ θ ∈ Ioo (-α) α := by
      rw [he,mul_lt_mul_iff_right₀ rp,← cos_abs θ,
        strictAntiOn_cos.lt_iff_gt ⟨ha,by linarith⟩
          ⟨abs_nonneg _,(abs_lt.mpr hθ).le⟩,abs_lt]
      rfl
    by_cases h : θ ∈ Ioo (-α) α
    · rw [indicator_of_mem h]
      have hcos := hc θ (Ioo_subset_Icc_self h)
      have lo := div_nonneg ht hcos.le
      have hi := (div_lt_iff₀ hcos).mpr (htd.trans_lt (iff.mpr h))
      trans ∫ r in Ioi (0:ℝ), (Ioc (t/cos θ) ρ).indicator (fun z => z) r
      · apply setIntegral_congr_fun measurableSet_Ioi
        intro r hr
        simp [Set.indicator,raySlice hd (show 0 < r from hr),iff.mpr h]
      rw [integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_left.mpr (show Ioc (t/cos θ) ρ ⊆ Ioi 0 from fun _ hz => lo.trans_lt hz.1),
        ← intervalIntegral.integral_of_le hi.le,integral_id]
      unfold f
      ring
    · rw [indicator_of_notMem h]
      have hz : ∀ r ∈ Ioi (0:ℝ), r * (slice d t).indicator (fun _ => (1:ℝ)) (ray θ r) = 0 := by
        intro r hr
        rw [indicator_of_notMem (fun hh => h (iff.mp ((raySlice hd hr).mp hh).1)),mul_zero]
      exact (setIntegral_congr_fun measurableSet_Ioi hz).trans (by simp)
  rw [integral_indicator measurableSet_Ioo,Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.mpr (Ioo_subset_Ioo (by linarith) (by linarith)),← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith)]
  have it : IntervalIntegrable (fun x : ℝ => (1:ℝ)/(Real.cos x)^2) volume (-α) α := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by linarith)]
    exact continuousOn_const.div (Real.continuous_cos.pow 2).continuousOn
      (fun x hx => pow_ne_zero 2 (hc x hx).ne')
  unfold f
  rw [intervalIntegral.integral_sub intervalIntegrable_const (it.const_mul _),
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => hasDerivAt_tan
      (hc x (by rwa [uIcc_of_le (by linarith)] at hx)).ne') it,tan_neg,smul_eq_mul]
  ring

def loss := 1 - (√3/2)/(π/3)

lemma capRatio {d : ℝ} (hd : 1 ≤ d) (hu : d < ρ) :
    volume.real (slice d d) ≤ loss * volume.real (slice d 0) := by
  let α := arccos (d/ρ)
  have hp := Real.pi_pos
  have ha := arccos_nonneg (d/ρ)
  have hb : α ≤ π/6 := by
    have H : cos (π/6) ≤ d/ρ := by
      rw [cos_pi_div_six,le_div_iff₀ rp,ρ]
      field_simp
      exact hd
    exact (arccos_le_arccos H).trans_eq (arccos_cos (by linarith) (by linarith))
  have he : d = ρ*cos α := by
    unfold α
    rw [cos_arccos (by have := rp; exact le_trans (by norm_num) (div_nonneg (by linarith) this.le))
      ((div_le_one rp).mpr hu.le),mul_div_cancel₀ _ rp.ne']
  have hc := cos_pos_of_mem_Ioo (show α ∈ Ioo (-(π/2)) (π/2) by
    change 0 ≤ α at ha
    constructor <;> linarith)
  change 0 ≤ α at ha
  have ht : d^2 * tan α = ρ^2/2 * sin (2*α) := by
    rw [he,tan_eq_sin_div_cos,sin_two_mul]
    field_simp
  have hj : (√3/2)/(π/3) * (2*α) ≤ sin (2*α) := by
    let x := 2*α / (π/3)
    have hx : 0 ≤ x := by unfold x; positivity
    have hx' : x ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have hh := strictConcaveOn_sin_Icc.concaveOn.2 ⟨le_rfl, hp.le⟩
      ⟨show 0 ≤ π/3 by positivity,by linarith⟩ (sub_nonneg.mpr hx') hx (by ring)
    rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,sin_zero,sin_pi_div_three,
      mul_zero,zero_add,zero_add,show x*(π/3) = 2*α by unfold x; field_simp] at hh
    convert hh using 1
    unfold x
    ring
  rw [area hd (by linarith) le_rfl ha hb he,area hd le_rfl (by linarith) ha hb he,ht,loss]
  linarith [mul_le_mul_of_nonneg_left hj (sq_nonneg ρ)]

def frame (p q : E) : E ≃ₗᵢ[ℝ] ℂ :=
  let e := Complex.orthonormalBasisOneI.repr.symm
  e.trans (ℝ ∙ (e (q-p) - (‖q-p‖ : ℂ)))ᗮ.reflection

lemma frame_eq (p q : E) : frame p q (q-p) = (‖q-p‖ : ℂ) := by
  apply Submodule.reflection_sub
  rw [Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
  exact Complex.orthonormalBasisOneI.repr.symm.norm_map _

def half (p q : E) := ‖q-p‖/2
def sector (p q : E) := (fun x => frame p q (x-p)) ⁻¹' slice (half p q) 0
def cap (p q : E) := {x | dist x p ≤ ρ ∧ dist x q < dist x p}

lemma closer {p q : E} (hn : p ≠ q) (x : E) :
    dist x q < dist x p ↔ half p q < (frame p q (x-p)).re := by
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hn.symm)
  rw [← pow_lt_pow_iff_left₀ dist_nonneg dist_nonneg (by decide : 2 ≠ (0:ℕ)),
    dist_eq_norm,dist_eq_norm,show x-q = x-p-(q-p) by abel,
    ← (frame p q).norm_map (x-p-(q-p)),← (frame p q).norm_map (x-p),map_sub,frame_eq]
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.ofReal_re,Complex.ofReal_im,sub_zero,half]
  constructor <;> intro h
  · apply lt_of_mul_lt_mul_left _ hp.le
    nlinarith
  · nlinarith [mul_lt_mul_of_pos_left h hp]

lemma preVol (p q : E) (t : ℝ) :
    volume.real ((fun x => frame p q (x-p)) ⁻¹' slice (half p q) t) =
      volume.real (slice (half p q) t) :=
  ((frame p q).measurePreserving.comp (measurePreserving_sub_right volume p)).measureReal_preimage
    (measurable _ _).nullMeasurableSet

lemma capBound {p q : E} (hd : 2 ≤ dist p q) :
    volume.real (cap p q) ≤ loss * volume.real (sector p q) := by
  have hn : p ≠ q := by intro h; rw [h,dist_self] at hd; norm_num at hd
  have hh : 1 ≤ half p q := by rw [half,← dist_eq_norm,dist_comm]; linarith
  have eq : cap p q = (fun x => frame p q (x-p)) ⁻¹' slice (half p q) (half p q) := by
    ext x
    simp only [cap,mem_ofPred_eq,mem_preimage,slice,closer hn]
    simp only [dist_eq_norm,
      LinearIsometryEquiv.norm_map]
    exact ⟨fun h => ⟨h.1,(mul_le_mul_of_nonneg_right h.1 (by linarith : 0 ≤ half p q)).trans_lt
      (mul_lt_mul_of_pos_left h.2 rp),h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
  rw [eq,sector,preVol,preVol]
  by_cases hu : half p q < ρ
  · exact capRatio hh hu
  have empty (t) : slice (half p q) t = ∅ := by
    apply eq_empty_of_forall_notMem
    intro z hz
    exact hz.2.1.not_ge ((mul_le_mul_of_nonneg_left (Complex.re_le_norm z) rp.le).trans
      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (le_of_not_gt hu) (norm_nonneg _)))
  simp [empty]

lemma extend {x p q : E} (hd : 2 ≤ dist p q) (h : x ∈ sector p q) :
    p + (ρ/‖x-p‖) • (x-p) ∈ cap p q := by
  have hn : p ≠ q := by intro h; rw [h,dist_self] at hd; norm_num at hd
  change frame p q (x-p) ∈ slice _ _ at h
  have ht := h.2.1
  have hx : 0 < ‖x-p‖ := by
    apply norm_pos_iff.mpr
    intro he
    simp [he] at ht
  rw [LinearIsometryEquiv.norm_map] at ht
  rw [cap,mem_ofPred_eq,closer hn,dist_eq_norm,add_sub_cancel_left,
    norm_smul,Real.norm_of_nonneg (div_nonneg rp.le hx.le),div_mul_cancel₀ _ hx.ne',
    map_smul,Complex.smul_re,smul_eq_mul]
  exact ⟨le_rfl,by field_simp; linarith⟩

lemma disc (p : E) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (closedBall p r) = r^2*π := by
  rw [measureReal_def,EuclideanSpace.volume_closedBall_fin_two,ENNReal.toReal_mul,
    ENNReal.toReal_pow,ENNReal.toReal_ofReal hr,ENNReal.toReal_ofReal pi_pos.le]

lemma sectorSub (p q : E) : sector p q ⊆ closedBall p ρ := by
  intro x hx
  have hh : ‖frame p q (x-p)‖ ≤ ρ := hx.1
  rwa [mem_closedBall,dist_eq_norm,← (frame p q).norm_map]

def cell (s : Finset E) (p : E) := closedBall p ρ \ ⋃ q ∈ s, cap p q

lemma capMeas (p q : E) : MeasurableSet (cap p q) :=
  measurableSet_closedBall.inter (measurableSet_lt
    (measurable_id.dist measurable_const) (measurable_id.dist measurable_const))

lemma cellMeas (s : Finset E) (p : E) : MeasurableSet (cell s p) :=
  measurableSet_closedBall.diff (s.measurableSet_biUnion (fun _ _ => capMeas _ _))

lemma lower (s : Finset E) (hs : Packing (s : Set E)) {p : E} (hp : p ∈ s) :
    √12 ≤ volume.real (cell s p) := by
  classical
  let t := s.erase p
  have aux {q} (hq : q ∈ t) : 2 ≤ dist p q :=
    hs hp (Finset.mem_erase.mp hq).2 (Finset.mem_erase.mp hq).1.symm
  have dis : (t : Set E).PairwiseDisjoint (sector p) := by
    intro q hq r hr hn
    apply Set.disjoint_left.mpr
    intro x h₁ h₂
    have H := extend (aux hq) h₁
    exact unique H.1 H.2 (extend (aux hr) h₂).2 (aux hq) (aux hr)
      (hs (Finset.mem_erase.mp hq).2 (Finset.mem_erase.mp hr).2 hn)
  have he : (⋃ q ∈ s, cap p q) = ⋃ q ∈ t, cap p q := by
    ext x
    simp only [mem_iUnion₂,t,Finset.mem_erase,cap,mem_ofPred_eq]
    grind
  have hsub : (⋃ q ∈ t, cap p q) ⊆ closedBall p ρ := by
    intro x hx
    obtain ⟨q,_,h⟩ := mem_iUnion₂.mp hx
    exact h.1
  have hsec : (⋃ q ∈ t, sector p q) ⊆ closedBall p ρ :=
    iUnion₂_subset fun q _ => sectorSub p q
  have hub := measureReal_mono (μ := volume) hsec measure_closedBall_lt_top.ne
  rw [measureReal_biUnion_finset dis (fun q _ => (measurable _ _).preimage
      (show Measurable (fun x => frame p q (x-p)) by fun_prop))
    (fun q _ => (measure_mono (sectorSub p q)).trans_lt measure_closedBall_lt_top |>.ne),
    disc p rp.le] at hub
  have hl : 0 ≤ loss := by
    unfold loss
    rw [sub_nonneg,div_le_one (by positivity)]
    nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 3),pi_gt_three]
  have hc := (measureReal_biUnion_finset_le (μ := volume) t (cap p)).trans
    (Finset.sum_le_sum (fun q hq => capBound (aux hq)))
  rw [← Finset.mul_sum] at hc
  rw [cell,he,measureReal_sdiff hsub (t.measurableSet_biUnion (fun _ _ => capMeas _ _))
    measure_closedBall_lt_top.ne,disc p rp.le]
  have h := hc.trans (mul_le_mul_of_nonneg_left hub hl)
  have val : ρ^2*π-loss*(ρ^2*π) = √12 := by
    rw [rs,loss,show √12 = 2*√3 by
      apply (sqrt_eq_iff_eq_sq (by norm_num) (by positivity)).mpr
      rw [mul_pow,sq_sqrt (by norm_num)]; norm_num]
    field_simp
    ring
  linarith

lemma estimate (s : Finset E) (hs : Packing (s : Set E)) {R : ℝ} (hr : 0 < R)
    (h : ∀ p ∈ s, ‖p‖ ≤ R) : s.card * √12 ≤ (R+2)^2*π := by
  have hd : (s : Set E).Pairwise (Function.onFun (AEDisjoint volume) (cell s)) := by
    intro p hp q hq hn
    have ne : AffineSubspace.perpBisector p q ≠ ⊤ := by
      intro he
      have hh : p ∈ AffineSubspace.perpBisector p q := by rw [he]; trivial
      rw [AffineSubspace.mem_perpBisector_iff_dist_eq,dist_self] at hh
      exact hn (dist_eq_zero.mp hh.symm)
    apply measure_mono_null _ (Measure.addHaar_affineSubspace volume _ ne)
    intro x hx
    rw [SetLike.mem_coe,AffineSubspace.mem_perpBisector_iff_dist_eq]
    exact le_antisymm (le_of_not_gt fun h' => hx.1.2
      (mem_iUnion₂.mpr ⟨q,hq,hx.1.1,h'⟩)) (le_of_not_gt fun h' => hx.2.2
        (mem_iUnion₂.mpr ⟨p,hp,hx.2.1,h'⟩))
  have sub : (⋃ p ∈ s, cell s p) ⊆ closedBall 0 (R+2) := by
    intro x hx
    obtain ⟨p,hp,hx⟩ := mem_iUnion₂.mp hx
    have hu : ρ ≤ 2 := by nlinarith [rs]
    apply mem_closedBall.mpr
    linarith [mem_closedBall.mp hx.1,dist_triangle x p 0,dist_zero_right p,h p hp]
  have hv := measureReal_mono (μ := volume) sub measure_closedBall_lt_top.ne
  rw [measureReal_biUnion_finset₀ hd (fun p _ => (cellMeas s p).nullMeasurableSet)
    (fun p _ => (measure_mono (show cell s p ⊆ closedBall p ρ from sdiff_subset)).trans_lt
      measure_closedBall_lt_top |>.ne),disc _ (by positivity)] at hv
  have ht := (Finset.sum_le_sum (fun p hp => lower s hs hp)).trans hv
  simpa using ht

/-- geo.packing.hexagonal.proof. Disjoint caps and their angular sectors bound each finite cut. -/
theorem hexagonal {P : Set E} (h : Packing P) : upperDensity P ≤ π / √12 := by
  have lim : Tendsto (fun R : ℝ => (1+2/R)^2*π / √12) atTop (𝓝 (π / √12)) := by
    simpa using ((((tendsto_const_nhds (x := (1:ℝ))).add
      ((tendsto_const_nhds (x := (2:ℝ))).div_atTop tendsto_id)).pow 2).mul_const π).div_const (√12)
  have hc : IsCoboundedUnder (· ≤ ·) atTop (ratio P) :=
    isCoboundedUnder_le_of_eventually_le _ (x := 0) (by
      filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
      unfold ratio
      positivity)
  rw [← lim.limsup_eq]
  refine limsup_le_limsup ?_ hc lim.isBoundedUnder_le
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hr
  let s := (finite_cut h R).toFinset
  have mem (p) : p ∈ s ↔ p ∈ cut P R := Finite.mem_toFinset _
  have hs : Packing (s : Set E) :=
    fun p hp q hq => h ((mem p).mp hp).1 ((mem q).mp hq).1
  have hi := estimate s hs hr (fun p hp => by simpa using ((mem p).mp hp).2)
  rw [ratio,ncard_eq_toFinset_card _ (finite_cut h R),
    show 1+2/R = (R+2)/R by field_simp,div_pow]
  field_simp
  exact hi

open MinkowskiHlawka
def hexVectors : Fin 2 → E := ![!₂[2,0],!₂[1,√3]]
lemma hexDet : (std 2).det hexVectors = 2*√3 := by
  simp [Module.Basis.det_apply,Matrix.det_fin_two,Module.Basis.toMatrix_apply,std,hexVectors]
def hexBasis : Module.Basis (Fin 2) ℝ E :=
  let ht := ((std 2).is_basis_iff_det (v := hexVectors)).mpr
    (by rw [hexDet,isUnit_iff_ne_zero]; positivity)
  Module.Basis.mk ht.1 ht.2.ge
abbrev A := Submodule.span ℤ (range hexBasis)
lemma vec : ⇑hexBasis = hexVectors := by simp [hexBasis,Module.Basis.coe_mk]

lemma hexVol : ZLattice.covolume A = 2*√3 := by
  rw [ZLattice.covolume_eq_det_mul_measureReal A volume (hexBasis.restrictScalars ℤ) (std 2),
    show Subtype.val ∘ ⇑(hexBasis.restrictScalars ℤ) = hexVectors from
      funext fun i => (hexBasis.restrictScalars_apply ℤ i).trans (congrFun vec i),hexDet,
    measureReal_def,measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped _ volume)]
  simp [std, OrthonormalBasis.volume_parallelepiped]

lemma shortest (x : E) (hx : x ∈ A) (hn : x ≠ 0) : 2 ≤ ‖x‖ := by
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hx
  rw [vec] at hn ⊢
  have he : c 0 ≠ 0 ∨ c 1 ≠ 0 := by
    by_contra! h
    exact hn (by simp [Fin.sum_univ_succ,h.1,h.2])
  have low : 1 ≤ c 0^2+c 0*c 1+c 1^2 := by
    rcases he with h|h
    · nlinarith [sq_pos_of_ne_zero h,sq_nonneg (c 0+c 1),sq_nonneg (c 1)]
    · nlinarith [sq_pos_of_ne_zero h,sq_nonneg (c 0+c 1),sq_nonneg (c 0)]
  have H : (1:ℝ) ≤ (c 0:ℝ)^2+c 0*c 1+(c 1:ℝ)^2 := by exact_mod_cast low
  apply le_of_sq_le_sq _ (norm_nonneg _)
  simp [EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ,hexVectors,← Int.cast_smul_eq_zsmul ℝ]
  nlinarith [congrArg (· * (c 1:ℝ)^2) (sq_sqrt (by norm_num : (0:ℝ) ≤ 3))]

/-- geo.packing.hexagonal.proof. The displayed basis attains the upper bound. -/
theorem equality : Packing (A : Set E) ∧ upperDensity (A : Set E) = π / √12 := by
  constructor
  · intro p hp q hq hn
    rw [dist_eq_norm]
    exact shortest _ (A.sub_mem hp hq) (sub_ne_zero.mpr hn)
  · have hh := disc (0:E) zero_le_one
    rw [vol _ zero_le_one,one_pow,one_mul,one_mul] at hh
    rw [upperDensity,(asymptotic A).limsup_eq,hh,hexVol,show √12 = 2*√3 by
      apply (sqrt_eq_iff_eq_sq (by norm_num) (by positivity)).mpr
      rw [mul_pow,sq_sqrt (by norm_num)]; norm_num]

/-- geo.packing.hexagonal.proof. The first generator is a shortest vector. -/
theorem minimumHex : ∃ x ∈ A, x ≠ 0 ∧ ‖x‖ = 2 ∧ ∀ y ∈ A, y ≠ 0 → ‖x‖ ≤ ‖y‖ := by
  have hx : hexVectors 0 ∈ A := Submodule.subset_span ⟨0,congrFun vec 0⟩
  have he : ‖hexVectors 0‖ = 2 := by
    have hh : ‖hexVectors 0‖^2 = 4 := by
      norm_num [hexVectors,EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ]
    nlinarith [norm_nonneg (hexVectors 0)]
  refine ⟨_,hx,norm_pos_iff.mp (by rw [he]; norm_num),he,?_⟩
  rw [he]
  exact shortest

/-- geo.packing.hexagonal.proof. Thue's bound and its attainment. -/
theorem thue :
    (∀ P : Set E, Packing P → upperDensity P ≤ π / √12) ∧
    Packing (A : Set E) ∧ upperDensity (A : Set E) = π / √12 :=
  ⟨fun _ hp => hexagonal hp,equality⟩

end Arche.Lessons.Packing.Hexagonal
