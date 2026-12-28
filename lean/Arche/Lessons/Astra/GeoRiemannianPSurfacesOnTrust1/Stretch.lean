import Mathlib

namespace Arche.Lessons.Astra.GeoRiemannianPSurfacesOnTrust1.Stretch

open scoped ContDiff Topology
open Set MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E}

private noncomputable def scale (φ : E → ℝ) (x : E) :=
  ∫ t in (0:ℝ)..1, (φ (t • x))⁻¹

/-- On a ray the new scalar coordinate is a primitive of a positive function. -/
private lemma along (ho : IsOpen U) (hs : StarConvex ℝ 0 U)
    (φ : E → ℝ) (hp : ContDiff ℝ ∞ φ) (he : ∀ x, 0 < φ x ↔ x ∈ U)
    {x : E} (hx : x ∈ U) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun s : ℝ => s * scale φ (s • x)) (φ (r • x))⁻¹ r := by
  let g (s : ℝ) := (φ (s • x))⁻¹
  have co : IsOpen {s : ℝ | s • x ∈ U} :=
    ho.preimage (show Continuous (fun s : ℝ => s • x) by fun_prop)
  have cg : ∀ s : ℝ, s • x ∈ U → ContinuousAt g s := by
    intro s h
    exact (hp.continuous.comp (show Continuous (fun t : ℝ => t • x) by fun_prop)).continuousAt.inv₀
      ((he _).mpr h).ne'
  have hxr := hs.smul_mem hx hr.1 hr.2
  have ci : ContinuousOn g (uIcc 0 r) := by
    rw [uIcc_of_le hr.1]
    exact fun t ht => (cg t (hs.smul_mem hx ht.1 (ht.2.trans hr.2))).continuousWithinAt
  have eq : (fun s : ℝ => s * scale φ (s • x)) = fun s => ∫ t in (0:ℝ)..s, g t := by
    funext s
    simpa only [g, scale, smul_eq_mul, mul_smul, zero_mul, one_mul] using
      intervalIntegral.smul_integral_comp_mul_right (a := 0) (b := 1) g s
  rw [eq]
  exact intervalIntegral.integral_hasDerivAt_right ci.intervalIntegrable
    (ContinuousAt.stronglyMeasurableAtFilter co cg r hxr) (cg r hxr)

private lemma inj {L : E → ℝ}
    (pos : ∀ x ∈ U, 0 < L x)
    (mono : ∀ x ∈ U, StrictMonoOn (fun s : ℝ => s * L (s • x)) (Icc 0 1)) :
    InjOn (fun x => L x • x) U := by
  have aux (x y : E) (hx : x ∈ U) (hy : y ∈ U)
      (e : L x • x = L y • y) (h : L x ≤ L y) : x = y := by
    let s := L x / L y
    have py := pos y hy
    have hs : s ∈ Icc (0:ℝ) 1 := ⟨div_nonneg (pos x hx).le py.le, (div_le_one py).mpr h⟩
    have sy : s • x = y := by
      unfold s
      rw [div_eq_inv_mul,mul_smul,e,inv_smul_smul₀ py.ne']
    have se : s = 1 := by
      apply (mono x hx).injOn hs (right_mem_Icc.mpr zero_le_one)
      dsimp only
      rw [sy,one_smul,one_mul,div_mul_cancel₀ _ py.ne']
    rwa [se,one_smul] at sy
  intro x hx y hy e
  rcases le_total (L x) (L y) with h|h
  · exact aux x y hx hy e h
  · exact (aux y x hy hx e.symm h).symm

private lemma derivative {L : E → ℝ} {x : E}
    (d : DifferentiableAt ℝ L x) (pos : 0 < L x)
    {c : ℝ} (hc : 0 < c) (ray : HasDerivAt (fun s : ℝ => s * L (s • x)) c 1) :
    Function.Injective (fderiv ℝ (fun y => L y • y) x) := by
  let D := fderiv ℝ L x
  have chain : HasDerivAt (fun s : ℝ => L (s • x)) (D x) 1 := by
    have hd : HasFDerivAt L D ((1 : ℝ) • x) := by
      rw [one_smul]
      exact d.hasFDerivAt
    simpa only [one_smul,Function.comp_def] using
      hd.comp_hasDerivAt (1:ℝ) ((hasDerivAt_id' (1:ℝ)).smul_const x)
  have eq : L x + D x = c := by
    simpa only [one_smul,one_mul] using (((hasDerivAt_id' (1:ℝ)).mul chain).unique ray)
  have df : HasFDerivAt (fun y => L y • y)
      (L x • (1 : E →L[ℝ] E) + D.smulRight x) x :=
    d.hasFDerivAt.smul (hasFDerivAt_id (𝕜 := ℝ) x)
  rw [df.fderiv]
  have ker (v : E) (h : L x • v + D v • x = 0) : v = 0 := by
    have e := congrArg D h
    rw [map_add,map_smul,map_smul,map_zero,smul_eq_mul,smul_eq_mul] at e
    have dv : D v = 0 := by
      apply (mul_eq_zero.mp (show c * D v = 0 by rw [← eq]; nlinarith)).resolve_left hc.ne'
    rw [dv,zero_smul,add_zero] at h
    exact (smul_eq_zero.mp h).resolve_left pos.ne'
  intro y z e
  apply sub_eq_zero.mp
  apply ker
  exact (map_sub (L x • (1 : E →L[ℝ] E) + D.smulRight x) y z).trans (sub_eq_zero.mpr e)

/-- Stretch each ray by integrating the reciprocal of φ. -/
theorem stretch [FiniteDimensional ℝ E]
    (ho : IsOpen U) (hz : (0:E) ∈ U) (hs : StarConvex ℝ 0 U)
    (φ : E → ℝ) (hp : ContDiff ℝ ∞ φ) (he : ∀ x, 0 < φ x ↔ x ∈ U)
    (smooth : ContDiffOn ℝ ∞ (fun x => ∫ t in (0:ℝ)..1, (φ (t • x))⁻¹) U)
    (surj : SurjOn (fun x => (∫ t in (0:ℝ)..1, (φ (t • x))⁻¹) • x) U univ) :
    ∃ F : E → E, ContDiffOn ℝ ∞ F U ∧ BijOn F U univ ∧
      ∀ x ∈ U, Function.Injective (fderiv ℝ F x) := by
  have mono (x : E) (hx : x ∈ U) :
      StrictMonoOn (fun s : ℝ => s * scale φ (s • x)) (Icc 0 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact fun _ ht => (along ho hs φ hp he hx ht).continuousAt.continuousWithinAt
    · intro t ht
      have h := interior_subset ht
      rw [(along ho hs φ hp he hx h).deriv]
      exact inv_pos.mpr ((he _).mpr (hs.smul_mem hx h.1 h.2))
  have pos (x : E) (hx : x ∈ U) : 0 < scale φ x := by
    by_cases h : x = 0
    · subst x
      simpa [scale] using (inv_pos.mpr ((he _).mpr hz))
    simpa using mono x hx (left_mem_Icc.mpr zero_le_one)
      (right_mem_Icc.mpr zero_le_one) zero_lt_one
  refine ⟨fun x => scale φ x • x, smooth.smul contDiffOn_id,
    ⟨mapsTo_univ _ _,inj pos mono,surj⟩,?_⟩
  intro x hx
  refine derivative ((smooth.differentiableOn (by simp) x hx).differentiableAt
    (ho.mem_nhds hx)) (pos x hx) (inv_pos.mpr ((he x).mpr hx)) ?_
  simpa only [one_smul] using along ho hs φ hp he hx (right_mem_Icc.mpr zero_le_one)

end Arche.Lessons.Astra.GeoRiemannianPSurfacesOnTrust1.Stretch
