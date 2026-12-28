import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevTopIntersectionsPoincareHopfCalmPlaces1.Test
noncomputable section
open InnerProductSpace Complex Filter Set Topology
open scoped RealInnerProductSpace

variable {h : ℂ → ℝ} {z : ℂ}

theorem smooth (hc : ContDiffAt ℝ 2 h z) : ContDiffAt ℝ 1 (gradient h) z :=
  (toDual ℝ ℂ).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp z
    (hc.fderiv_right (by norm_num))

private abbrev H (h : ℂ → ℝ) (z : ℂ) := fderiv ℝ (gradient h) z

private lemma symm (hc : ContDiffAt ℝ 2 h z) : (H h z 1).im = (H h z I).re := by
  have hh (v w : ℂ) : fderiv ℝ (fderiv ℝ h) z v w = ⟪H h z v, w⟫ := by
    have e := (toDual ℝ ℂ).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp z
      ((smooth hc).differentiableAt (by simp)).hasFDerivAt
    change HasFDerivAt ((toDual ℝ ℂ) ∘ gradient h) _ z at e
    rw [toDual_comp_gradient] at e
    rw [e.fderiv]
    rfl
  have he := hc.isSymmSndFDerivAt (by simp) 1 I
  rw [hh, hh] at he
  simpa [Complex.inner] using he

private lemma det (A : ℂ →L[ℝ] ℂ) :
    A.det = (A 1).re * (A I).im - (A 1).im * (A I).re := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]
  ring

private lemma quad {A : ℂ →L[ℝ] ℂ} (s : (A 1).im = (A I).re) (x y : ℝ) :
    ⟪A (x • (1 : ℂ) + y • I), x • (1 : ℂ) + y • I⟫ =
      (A 1).re*x^2 + 2*(A I).re*x*y + (A I).im*y^2 := by
  rw [map_add, map_smul, map_smul]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  simp [Complex.inner, s]
  ring

/-- Two applications of the mean value theorem on a ray through the critical point. -/
private lemma ray (hz : gradient h z = 0) {v : ℂ} {t : ℝ} (ht : 0 < t)
    (hc : ∀ s ∈ Icc 0 t, ContDiffAt ℝ 2 h (z + s • v)) :
    ∃ r ∈ Ioo 0 t, ∃ k : ℝ, 0 < k ∧
      h (z + t • v) - h z = k * ⟪H h (z + r • v) v, v⟫ := by
  let p := fun s : ℝ => z + s • v
  have hp (s : ℝ) : HasDerivAt p v s := by
    simpa [p] using ((hasDerivAt_id s).smul_const v).const_add z
  let g := fun s => ⟪gradient h (p s), v⟫
  have hd (s : ℝ) (hs : s ∈ Icc 0 t) : HasDerivAt (h ∘ p) (g s) s := by
    unfold g
    rw [inner_gradient_left]
    exact ((hc s hs).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s (hp s)
  obtain ⟨s,hs,eq⟩ := exists_hasDerivAt_eq_slope (h ∘ p) g ht
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => hd x (Ioo_subset_Icc_self hx))
  let q := fun r => ⟪H h (p r) v, v⟫
  have hd' (r : ℝ) (hr : r ∈ Icc 0 s) : HasDerivAt g (q r) r := by
    have hh := ((smooth (hc r ⟨hr.1, hr.2.trans hs.2.le⟩)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt r (hp r)
    have aux := hh.inner ℝ (hasDerivAt_const r v)
    simp only [inner_zero_right, zero_add] at aux
    exact aux
  obtain ⟨r,hr,eq'⟩ := exists_hasDerivAt_eq_slope g q hs.1
    (fun x hx => (hd' x hx).continuousAt.continuousWithinAt)
    (fun x hx => hd' x (Ioo_subset_Icc_self hx))
  refine ⟨r,⟨hr.1, hr.2.trans hs.2⟩, t*s, mul_pos ht hs.1, ?_⟩
  have h0 : g 0 = 0 := by simp only [g, p, zero_smul, add_zero, hz, inner_zero_left]
  rw [h0, sub_zero, sub_zero, eq_div_iff hs.1.ne'] at eq'
  rw [sub_zero, eq_div_iff ht.ne', ← eq'] at eq
  simp only [Function.comp_apply, p, zero_smul, add_zero, q] at eq
  rw [← eq]
  ring

private lemma necessary (hc : ContDiffAt ℝ 2 h z) (hz : gradient h z = 0)
    {k : ℝ} (he : ∀ᶠ y in 𝓝 z, 0 ≤ k * (h y - h z)) (v : ℂ) :
    0 ≤ k * ⟪H h z v, v⟫ := by
  by_contra! hneg
  have ha : ContinuousAt (H h) z := (smooth hc).continuousAt_fderiv one_ne_zero
  have hq : ContinuousAt (fun y => k * ⟪H h y v, v⟫) z :=
    continuousAt_const.mul ((ha.clm_apply continuousAt_const).inner continuousAt_const)
  have hp : Tendsto (fun s : ℝ => z + s • v) (𝓝 0) (𝓝 z) := by
    simpa using (show ContinuousAt (fun s : ℝ => z + s • v) 0 by fun_prop).tendsto
  obtain ⟨ε,hε,hh⟩ := Metric.eventually_nhds_iff.mp
    (hp.eventually ((he.and (hc.eventually (by simp))).and (hq.eventually (gt_mem_nhds hneg))))
  have hj (s : ℝ) (hs : s ∈ Icc 0 (ε/2)) := hh (y := s) (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    exact hs.2.trans_lt (half_lt_self hε))
  obtain ⟨r, hr, l, hl, eq⟩ := ray hz (v := v) (half_pos hε) (fun s hs => (hj s hs).1.2)
  have hn := (hj r (Ioo_subset_Icc_self hr)).2
  have hle := (hj (ε/2) (right_mem_Icc.mpr (half_pos hε).le)).1.1
  rw [eq, mul_left_comm] at hle
  exact (mul_neg_of_pos_of_neg hl hn).not_ge hle

private lemma force {A : ℂ →L[ℝ] ℂ} (s : (A 1).im = (A I).re) {k : ℝ} (hk : k ≠ 0)
    (hp : ∀ v, 0 ≤ k * ⟪A v, v⟫) (hd : A.det ≠ 0) : 0 < A.det := by
  have h (x y : ℝ) := hp (x • (1 : ℂ) + y • I)
  simp_rw [quad s] at h
  have nn : 0 ≤ k * (A 1).re := by simpa using h 1 0
  rcases nn.eq_or_lt with he|he
  · have e := (mul_eq_zero.mp he.symm).resolve_left hk
    have ne : (A I).re ≠ 0 := by
      intro he'
      apply hd
      rw [det, e, he']
      ring
    have h' := h ((-k - (A I).im)/(2*(A I).re)) 1
    rw [e, zero_mul, zero_add, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero ne)] at h'
    nlinarith [sq_pos_of_ne_zero hk]
  · suffices 0 ≤ k * (A 1).re * A.det from
      lt_of_le_of_ne (nonneg_of_mul_nonneg_right this he) hd.symm
    rw [det, s]
    convert h (-(A I).re) (A 1).re using 1
    ring

private lemma sign {A : ℂ →L[ℝ] ℂ} (s : (A 1).im = (A I).re)
    (hd : 0 < A.det) (v : ℂ) : 0 ≤ (A 1).re * ⟪A v, v⟫ := by
  have hv : v = v.re • (1 : ℂ) + v.im • I := by simp [Complex.real_smul]
  change 0 ≤ (A 1).re * (fun w => ⟪A w, w⟫) v
  conv_rhs => rhs; rw [hv]
  dsimp only
  rw [quad s]
  have h := add_nonneg (sq_nonneg ((A 1).re*v.re + (A I).re*v.im))
    (mul_nonneg hd.le (sq_nonneg v.im))
  rw [det, s] at h
  convert h using 1
  ring

private lemma sufficient (hc : ContDiffAt ℝ 2 h z) (hz : gradient h z = 0)
    (hd : 0 < (H h z).det) : IsLocalExtr h z := by
  let k := (H h z 1).re
  have hk : k ≠ 0 := by
    intro he
    have Hpos := hd
    rw [det, symm hc, show (H h z 1).re = 0 from he] at Hpos
    nlinarith
  have ha : ContinuousAt (H h) z := (smooth hc).continuousAt_fderiv one_ne_zero
  have hs : ContinuousAt (fun y => (H h y).det) z := by
    simp_rw [det]
    have h1 : ContinuousAt (fun y => H h y 1) z := ha.clm_apply continuousAt_const
    have hi : ContinuousAt (fun y => H h y I) z := ha.clm_apply continuousAt_const
    exact (h1.re.mul hi.im).sub (h1.im.mul hi.re)
  have he : ContinuousAt (fun y => k * (H h y 1).re) z :=
    continuousAt_const.mul (ha.clm_apply continuousAt_const).re
  have hp : ∀ᶠ y in 𝓝 z, 0 ≤ k * (h y - h z) := by
    obtain ⟨ε,hε,hh⟩ := Metric.eventually_nhds_iff.mp
      (((hc.eventually (by simp)).and (hs.eventually (lt_mem_nhds hd))).and
        (he.eventually (lt_mem_nhds (mul_self_pos.mpr hk))))
    filter_upwards [Metric.ball_mem_nhds z hε] with y hy
    have hj (s : ℝ) (hs : s ∈ Icc 0 1) := hh (y := z + s • (y-z)) (by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hs.2)
        (by rwa [← dist_eq_norm]))
    obtain ⟨r, hr, l, hl, eq⟩ := ray hz (v := y-z) zero_lt_one (fun s hs => (hj s hs).1.1)
    rw [one_smul, add_sub_cancel] at eq
    obtain ⟨⟨hc',hd'⟩,hp'⟩ := hj r (Ioo_subset_Icc_self hr)
    rw [eq, mul_left_comm]
    apply mul_nonneg hl.le
    apply nonneg_of_mul_nonneg_right _ hp'
    rw [mul_mul_mul_comm]
    exact mul_nonneg (mul_self_nonneg k) (sign (symm hc') hd' _)
  rcases lt_or_gt_of_ne hk with hn|hn
  · right
    filter_upwards [hp] with y hy
    exact sub_nonpos.mp (nonpos_of_mul_nonneg_right hy hn)
  · left
    filter_upwards [hp] with y hy
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hy hn)

theorem test (hc : ContDiffAt ℝ 2 h z) (hz : gradient h z = 0)
    (hd : (fderiv ℝ (gradient h) z).det ≠ 0) :
    IsLocalExtr h z ↔ 0 < (fderiv ℝ (gradient h) z).det := by
  refine ⟨?_, sufficient hc hz⟩
  rintro (hmin|hmax)
  · exact force (symm hc) one_ne_zero (necessary hc hz
      (hmin.mono fun y hy => by simpa using sub_nonneg.mpr hy)) hd
  · exact force (symm hc) (neg_ne_zero.mpr one_ne_zero) (necessary hc hz
      (hmax.mono fun y hy => by simpa using sub_nonpos.mpr hy)) hd

end
end Arche.Lessons.Astra.ClaimsDevTopIntersectionsPoincareHopfCalmPlaces1.Test
