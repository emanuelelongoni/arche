import Arche.Lessons.IntegralGeometry.SylvesterSides

/-!
# Four random points in a triangle (`geo.integral.sylvester`, part (b))
-/

namespace Arche.Lessons.IntegralGeometry.SylvesterTriangle
open Set Real MeasureTheory Lines Body SharedB ProbabilityTheory SylvesterSides
open scoped ENNReal Topology RealInnerProductSpace
noncomputable section

/-! ### Affine maps -/

lemma affine_coords (φ : Plane ≃ᵃ[ℝ] Plane) (z : Plane) : φ z = φ 0 +
    (z 0 • (φ !₂[1,0] - φ 0) + z 1 • (φ !₂[0,1] - φ 0)) := by
  have h (v : Plane) : φ v = φ.linear v + φ 0 := by
    have := φ.map_vadd 0 v
    simpa using this
  have hz : z = z 0 • (!₂[1,0] : Plane) + z 1 • (!₂[0,1] : Plane) := by
    apply plane_ext <;> simp
  rw [h z,h !₂[1,0],h !₂[0,1]]
  conv_lhs => rw [hz,map_add,map_smul,map_smul]
  simp only [add_sub_cancel_right]
  abel

/-- An affine map multiplies all oriented areas by the same number. -/
lemma dt_affine (φ : Plane ≃ᵃ[ℝ] Plane) (x y z : Plane) :
    dt (φ x) (φ y) (φ z) = dt (φ 0) (φ !₂[1,0]) (φ !₂[0,1]) * dt x y z := by
  rw [affine_coords φ x,affine_coords φ y,affine_coords φ z]
  simp only [dt,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
  ring

lemma factor_ne (φ : Plane ≃ᵃ[ℝ] Plane) : dt (φ 0) (φ !₂[1,0]) (φ !₂[0,1]) ≠ 0 := by
  intro h
  have := dt_affine φ (φ.symm 0) (φ.symm !₂[1,0]) (φ.symm !₂[0,1])
  rw [h,zero_mul,φ.apply_symm_apply,φ.apply_symm_apply,φ.apply_symm_apply] at this
  simp [dt] at this

/-- An affine map changes all areas by the same factor. -/
lemma volume_affine (φ : Plane ≃ᵃ[ℝ] Plane) : ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧
    ∀ S : Set Plane, volume (φ '' S) = c * volume S := by
  have h (v : Plane) : φ v = φ.linear v + φ 0 := by
    have := φ.map_vadd 0 v
    simpa using this
  refine ⟨ENNReal.ofReal |LinearMap.det (φ.linear : Plane →ₗ[ℝ] Plane)|,?_,
    ENNReal.ofReal_ne_top,fun S => ?_⟩
  · have := (LinearEquiv.isUnit_det' φ.linear).ne_zero
    simpa using this
  · have e : φ '' S = (fun x => x + φ 0) '' ((φ.linear : Plane →ₗ[ℝ] Plane) '' S) := by
      rw [image_image]; exact image_congr fun x _ => h x
    rw [e,image_add_right,measure_preimage_add_right,Measure.addHaar_image_linearMap]

lemma continuous_affine (φ : Plane ≃ᵃ[ℝ] Plane) : Continuous φ :=
  φ.toAffineMap.continuous_of_finiteDimensional

lemma isBody_image (φ : Plane ≃ᵃ[ℝ] Plane) {K : Set Plane} (hK : IsBody K) : IsBody (φ '' K) :=
  ⟨hK.1.image (continuous_affine φ),hK.2.affine_image φ.toAffineMap⟩

lemma A_image (φ : Plane ≃ᵃ[ℝ] Plane) {c : ℝ≥0∞} (hc : ∀ S : Set Plane, volume (φ '' S) = c * volume S)
    (S : Set Plane) : A (φ '' S) = c.toReal * A S := by
  rw [A,hc,ENNReal.toReal_mul,A]

/-- `F(1-F)` is the same for a set and its affine image. -/
lemma share_image (φ : Plane ≃ᵃ[ℝ] Plane) {K : Set Plane} (hK : IsBody K)
    (hi : (interior K).Nonempty) (x y : Plane) :
    share (φ '' K) (φ x) (φ y) * (1 - share (φ '' K) (φ x) (φ y)) =
      share K x y * (1 - share K x y) := by
  obtain ⟨c,h0,ht,hc⟩ := volume_affine φ
  have hcr : c.toReal ≠ 0 := (ENNReal.toReal_pos h0 ht).ne'
  have hd := dt_affine φ x y
  have key (x' y' : Plane) (h : ∀ z, 0 < dt (φ x) (φ y) (φ z) ↔ 0 < dt x' y' z) :
      share (φ '' K) (φ x) (φ y) = share K x' y' := by
    have e : φ '' K ∩ {z | 0 < dt (φ x) (φ y) z} = φ '' (K ∩ {z | 0 < dt x' y' z}) := by
      ext z; constructor
      · rintro ⟨⟨w,hw,rfl⟩,h'⟩; exact ⟨w,⟨hw,(h w).mp h'⟩,rfl⟩
      · rintro ⟨w,⟨hw,h'⟩,rfl⟩; exact ⟨⟨w,hw,rfl⟩,(h w).mpr h'⟩
    rw [share,share,e,A_image φ hc,A_image φ hc,mul_div_mul_left _ _ hcr]
  rcases lt_or_gt_of_ne (factor_ne φ) with h|h
  · rw [key y x (fun z => by
      rw [hd,dt_swap x y,mul_pos_iff,neg_pos]; simp [h,h.not_gt]),share_symm hK hi]
  · rw [key x y (fun z => by rw [hd,mul_pos_iff_of_pos_left h])]

lemma ν_image (φ : Plane ≃ᵃ[ℝ] Plane) {K : Set Plane} (hK : IsBody K) :
    (ν K).map φ = ν (φ '' K) := by
  obtain ⟨c,h0,ht,hc⟩ := volume_affine φ
  ext S hS
  rw [Measure.map_apply (continuous_affine φ).measurable hS,ν,ν,cond_apply hK.measurableSet,
    cond_apply (isBody_image φ hK).measurableSet,hc]
  have e : φ '' K ∩ S = φ '' (K ∩ φ ⁻¹' S) := by rw [image_inter_preimage]
  rw [e,hc,ENNReal.mul_inv (Or.inl h0) (Or.inl ht)]
  calc _ = (c⁻¹ * c) * ((volume K)⁻¹ * volume (K ∩ φ ⁻¹' S)) := by
        rw [ENNReal.inv_mul_cancel h0 ht,one_mul]
    _ = _ := by ring

lemma pair_image (φ : Plane ≃ᵃ[ℝ] Plane) {K : Set Plane} (hK : IsBody K)
    (hi : (interior K).Nonempty) :
    ((ν K).prod (ν K)).map (fun q => (φ q.1,φ q.2)) = (ν (φ '' K)).prod (ν (φ '' K)) := by
  have := prob_ν hK hi
  have hm := (continuous_affine φ).measurable
  rw [← ν_image φ hK]
  exact (Measure.map_prod_map (ν K) (ν K) hm hm).symm

lemma interior_image (φ : Plane ≃ᵃ[ℝ] Plane) {K : Set Plane} (hi : (interior K).Nonempty) :
    (interior (φ '' K)).Nonempty := by
  have e : φ '' interior K = φ.symm ⁻¹' interior K := φ.toEquiv.image_eq_preimage_symm _
  have ho : IsOpen (φ '' interior K) := by
    rw [e]; exact isOpen_interior.preimage (continuous_affine φ.symm)
  exact (hi.image φ).mono (interior_maximal (image_mono interior_subset) ho)

/-- The mean of `F(1-F)`, and so `p(K)`, is the same for all affine images of `K`. -/
theorem mean_image (φ : Plane ≃ᵃ[ℝ] Plane) {K : Set Plane} (hK : IsBody K)
    (hi : (interior K).Nonempty) : mean (φ '' K) = mean K := by
  have hm := (continuous_affine φ).measurable
  have hs := measurable_share (isBody_image φ hK) (interior_image φ hi)
  have hF : Measurable fun q : Plane × Plane =>
      share (φ '' K) q.1 q.2 * (1 - share (φ '' K) q.1 q.2) := hs.mul (measurable_const.sub hs)
  have hp : Measurable fun q : Plane × Plane => (φ q.1,φ q.2) :=
    (hm.comp measurable_fst).prodMk (hm.comp measurable_snd)
  rw [mean,← pair_image φ hK hi,integral_map hp.aemeasurable hF.aestronglyMeasurable,mean]
  exact integral_congr_ae (Filter.Eventually.of_forall fun q => share_image φ hK hi q.1 q.2)

/-- An affine map with given images of the corners `0`, `(1,0)` and `(0,1)`. -/
lemma exists_affine {a b c : Plane} (h : dt a b c ≠ 0) : ∃ φ : Plane ≃ᵃ[ℝ] Plane,
    φ 0 = a ∧ φ !₂[1,0] = b ∧ φ !₂[0,1] = c := by
  let L : Plane →ₗ[ℝ] Plane :=
    { toFun := fun x => x 0 • (b-a) + x 1 • (c-a)
      map_add' := fun x y => by simp only [PiLp.add_apply]; module
      map_smul' := fun r x => by simp only [PiLp.smul_apply,smul_eq_mul,RingHom.id_apply]; module }
  have hL : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h0 : x 0 * (b 0 - a 0) + x 1 * (c 0 - a 0) = 0 := by simpa [L] using congrFun (congrArg WithLp.ofLp hx) 0
    have h1 : x 0 * (b 1 - a 1) + x 1 * (c 1 - a 1) = 0 := by simpa [L] using congrFun (congrArg WithLp.ofLp hx) 1
    apply plane_ext
    · have : x 0 * dt a b c = 0 := by unfold dt; linear_combination (c 1-a 1)*h0-(c 0-a 0)*h1
      simpa [h] using this
    · have : x 1 * dt a b c = 0 := by unfold dt; linear_combination (b 0-a 0)*h1-(b 1-a 1)*h0
      simpa [h] using this
  let E := LinearEquiv.ofInjectiveEndo L hL
  refine ⟨E.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ Plane a),?_,?_,?_⟩
  · simp
  · change a + L _ = b
    simp [L]
  · change a + L _ = c
    simp [L]

/-! ### The triangle with the corners `0`, `(1,0)`, `(0,1)` -/

/-- The standard triangle. -/
def T : Set Plane := convexHull ℝ {0,!₂[1,0],!₂[0,1]}

lemma mem_T {z : Plane} : z ∈ T ↔ 0 ≤ z 0 ∧ 0 ≤ z 1 ∧ z 0 + z 1 ≤ 1 := by
  constructor
  · apply convexHull_min (t := {z : Plane | 0 ≤ z 0 ∧ 0 ≤ z 1 ∧ z 0 + z 1 ≤ 1})
    · rintro z (rfl|rfl|rfl) <;> simp
    · rintro x ⟨h1,h2,h3⟩ y ⟨h4,h5,h6⟩ a b ha hb hab
      simp only [mem_ofPred_eq,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
      refine ⟨by positivity,by positivity,?_⟩
      nlinarith
  · rintro ⟨h1,h2,h3⟩
    let w : Fin 3 → ℝ := ![1-z 0-z 1,z 0,z 1]
    let p : Fin 3 → Plane := ![0,!₂[1,0],!₂[0,1]]
    have e : z = ∑ i, w i • p i := by
      simp only [w,p,Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
      apply plane_ext <;> simp
    rw [e]
    apply (convex_convexHull ℝ _).sum_mem
    · intro i _; fin_cases i <;> simp only [w]
      · change 0 ≤ 1-z 0-z 1; linarith
      · exact h1
      · exact h2
    · simp [w,Fin.sum_univ_three]; ring
    · intro i _; apply subset_convexHull; fin_cases i <;> simp [p]

lemma isBody_T : IsBody T := isBody_convexHull (by simp)

lemma interior_T : (interior T).Nonempty := by
  have c0 : Continuous fun z : Plane => z 0 := by fun_prop
  have c1 : Continuous fun z : Plane => z 1 := by fun_prop
  have ho : IsOpen {z : Plane | 0 < z 0 ∧ 0 < z 1 ∧ z 0 + z 1 < 1} :=
    (isOpen_lt (f := fun _ => (0:ℝ)) continuous_const c0).inter
      ((isOpen_lt (f := fun _ => (0:ℝ)) continuous_const c1).inter
        (isOpen_lt (g := fun _ => (1:ℝ)) (c0.add c1) continuous_const))
  refine ⟨!₂[1/4,1/4],interior_maximal ?_ ho ?_⟩
  · rintro z ⟨h1,h2,h3⟩; exact mem_T.mpr ⟨h1.le,h2.le,h3.le⟩
  · simp; norm_num

/-- The area of the triangle that a line cuts off at the corner `0`. -/
lemma cut {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    A {z : Plane | 0 ≤ z 0 ∧ 0 ≤ z 1 ∧ t*z 0 + s*z 1 < s*t} = s*t/2 := by
  let S := {z : Plane | 0 ≤ z 0 ∧ 0 ≤ z 1 ∧ t*z 0 + s*z 1 < s*t}
  have c0 : Measurable fun z : Plane => z 0 := by fun_prop
  have c1 : Measurable fun z : Plane => z 1 := by fun_prop
  have hS : MeasurableSet S := (measurableSet_le measurable_const c0).inter
    ((measurableSet_le measurable_const c1).inter
      (measurableSet_lt ((c0.const_mul t).add (c1.const_mul s)) measurable_const))
  have hi : Measurable (S.indicator (1 : Plane → ℝ≥0∞)) := measurable_one.indicator hS
  have e : volume S = ENNReal.ofReal (s*t/2) := by
    rw [← lintegral_indicator_one hS,← mp_pair.lintegral_comp hi,Measure.volume_eq_prod,
      lintegral_prod _ (mcomp hi mp_pair.measurable).aemeasurable]
    have h (p : ℝ) : ∫⁻ q, S.indicator (1 : Plane → ℝ≥0∞) !₂[p,q] =
        (Icc 0 s).indicator (fun p => ENNReal.ofReal (t-t/s*p)) p := by
      have e1 : (fun q => S.indicator (1 : Plane → ℝ≥0∞) !₂[p,q]) =
          (if 0 ≤ p then Ico 0 (t-t/s*p) else ∅).indicator 1 := by
        funext q
        have : (!₂[p,q] : Plane) ∈ S ↔ q ∈ (if 0 ≤ p then Ico 0 (t-t/s*p) else ∅) := by
          change (0 ≤ p ∧ 0 ≤ q ∧ t*p+s*q < s*t) ↔ _
          split_ifs with h
          · simp only [h,true_and,mem_Ico]
            apply and_congr_right
            intro _
            have : t-t/s*p-q = (s*t-(t*p+s*q))/s := by field_simp; ring
            constructor
            · intro h
              have : 0 < t-t/s*p-q := by rw [this]; exact div_pos (by linarith) hs
              linarith
            · intro h
              have h' : 0 < (s*t-(t*p+s*q))/s := by rw [← this]; linarith
              have := (div_pos_iff_of_pos_right hs).mp h'
              linarith
          · simp [h]
        by_cases hq : (!₂[p,q] : Plane) ∈ S
        · rw [indicator_of_mem hq,indicator_of_mem (this.mp hq)]; rfl
        · rw [indicator_of_notMem hq,indicator_of_notMem (mt this.mpr hq)]
      rw [e1,lintegral_indicator_one (by split_ifs <;> measurability)]
      by_cases h : 0 ≤ p
      · rw [ite_eq_left h,volume_Ico,sub_zero]
        by_cases h' : p ≤ s
        · rw [indicator_of_mem (show p ∈ Icc 0 s from ⟨h,h'⟩)]
        · rw [indicator_of_notMem (show p ∉ Icc 0 s from fun h => h' h.2)]
          apply ENNReal.ofReal_of_nonpos
          have : t/s*p = t*(p/s) := by ring
          have h2 : 1 < p/s := (one_lt_div hs).mpr (not_le.mp h')
          nlinarith
      · rw [ite_eq_right h,indicator_of_notMem (show p ∉ Icc 0 s from fun h' => h h'.1)]; simp
    simp_rw [h]
    rw [lintegral_indicator measurableSet_Icc,Santalo.ofReal_interval hs.le (by fun_prop)]
    · congr 1
      rw [intervalIntegral.integral_sub (by simp) (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_const_mul]
      simp only [intervalIntegral.integral_const,integral_id,smul_eq_mul]
      field_simp; ring
    · rintro x ⟨h1,h2⟩
      have : t/s*x = t*(x/s) := by ring
      have h2 : x/s ≤ 1 := (div_le_one hs).mpr h2
      nlinarith
  change (volume S).toReal = _
  rw [e,ENNReal.toReal_ofReal (by positivity)]

lemma A_T : A T = 1/2 := by
  have h := cut one_pos one_pos
  rw [mul_one] at h
  rw [← h]
  have hn : volume {z | dt !₂[1,0] !₂[0,1] z = 0} = 0 := volume_line (fun h => by
    simpa using congrFun (congrArg WithLp.ofLp h) 0)
  unfold A
  congr 1
  apply measure_congr
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hn] with z hz
  change (z ∈ T) ↔ (0 ≤ z 0 ∧ 0 ≤ z 1 ∧ 1*z 0+1*z 1 < 1)
  rw [mem_T]
  have hz' : z 0 + z 1 ≠ 1 := by
    intro h; apply hz
    simp [dt]; linarith
  constructor
  · rintro ⟨h1,h2,h3⟩; exact ⟨h1,h2,by have := lt_of_le_of_ne h3 hz'; linarith⟩
  · rintro ⟨h1,h2,h3⟩; exact ⟨h1,h2,by linarith⟩

lemma volume_T : volume T = ENNReal.ofReal (1/2) := by rw [← A_T,ofReal_A isBody_T]

/-! ### Step 2: the change of variables -/

/-- The two points on the line through `(s,0)` and `(0,t)`; the variables are `α, β, s, t`. -/
def Φ (w : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![(1-w 0)*w 2,w 0*w 3,(1-w 1)*w 2,w 1*w 3]

/-- Four numbers as two points of the plane. -/
def pts (w : Fin 4 → ℝ) : Plane × Plane := (!₂[w 0,w 1],!₂[w 2,w 3])

lemma mp_four : MeasurePreserving (fun w : Fin 4 → ℝ => ((w 0,w 1),(w 2,w 3))) volume volume := by
  have h1 := volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0
  have h2 := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have h3 := volume_preserving_finTwoArrow ℝ
  have h4 := ((MeasurePreserving.id (volume : Measure ℝ)).prod
    ((MeasurePreserving.id (volume : Measure ℝ)).prod h3)).comp
    (((MeasurePreserving.id (volume : Measure ℝ)).prod h2).comp h1)
  have h5 := (measurePreserving_prodAssoc (volume : Measure ℝ) (volume : Measure ℝ)
    (volume : Measure (ℝ × ℝ))).symm.comp h4
  exact h5

lemma mp_pts : MeasurePreserving pts volume volume := (mp_pair.prod mp_pair).comp mp_four

/-- The derivative of `Φ`. -/
def J (w : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-w 2,0,1-w 0,0; w 3,0,0,w 0; 0,-w 2,1-w 1,0; 0,w 3,0,w 1]

lemma hasFDerivAt_Φ (w : Fin 4 → ℝ) :
    HasFDerivAt Φ (LinearMap.toContinuousLinearMap (Matrix.toLin' (J w))) w := by
  have h (i : Fin 4) : HasFDerivAt (fun w : Fin 4 → ℝ => w i)
      (ContinuousLinearMap.proj i : (Fin 4 → ℝ) →L[ℝ] ℝ) w := hasFDerivAt_apply i w
  rw [hasFDerivAt_pi']
  intro i
  fin_cases i
  · refine (((h 0).const_sub 1).mul (h 2)).congr_fderiv ?_
    ext v; simp [J,dotProduct,Fin.sum_univ_four]; ring
  · refine ((h 0).mul (h 3)).congr_fderiv ?_
    ext v; simp [J,dotProduct,Fin.sum_univ_four]; ring
  · refine (((h 1).const_sub 1).mul (h 2)).congr_fderiv ?_
    ext v; simp [J,dotProduct,Fin.sum_univ_four]; ring
  · refine ((h 1).mul (h 3)).congr_fderiv ?_
    ext v; simp [J,dotProduct,Fin.sum_univ_four]; ring

/-- The determinant has the absolute value `s t |α - β|`. -/
lemma det_J (w : Fin 4 → ℝ) :
    |(LinearMap.toContinuousLinearMap (Matrix.toLin' (J w))).det| = |w 2 * w 3 * (w 0 - w 1)| := by
  have : (LinearMap.toContinuousLinearMap (Matrix.toLin' (J w))).det = (J w).det := by
    exact Matrix.det_mulVecLin (J w)
  rw [this]
  have e : (J w).det = -(w 2 * w 3 * (w 0 - w 1)) ∨ (J w).det = w 2 * w 3 * (w 0 - w 1) := by
    rw [Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_four,J,Matrix.det_fin_three,Matrix.submatrix,Fin.succAbove]
    right; ring1
  rcases e with e|e
  · rw [e,abs_neg]
  · rw [e]

/-- The domain `α, β, s, t ∈ (0,1)`, `α ≠ β`. -/
def C : Set (Fin 4 → ℝ) := {w | (∀ i, w i ∈ Ioo (0:ℝ) 1) ∧ w 0 ≠ w 1}

lemma measurableSet_C : MeasurableSet C := by
  have e : C = {w | ∀ i, w i ∈ Ioo (0:ℝ) 1} ∩ {w | w 0 ≠ w 1} := rfl
  rw [e]
  apply MeasurableSet.inter
  · simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i => (measurable_pi_apply i) measurableSet_Ioo
  · exact (measurableSet_eq_fun (measurable_pi_apply 0) (measurable_pi_apply 1)).compl

lemma injOn_Φ : InjOn Φ C := by
  intro w hw v hv h
  have h0 : (1-w 0)*w 2 = (1-v 0)*v 2 := congrFun h 0
  have h1 : w 0*w 3 = v 0*v 3 := congrFun h 1
  have h2 : (1-w 1)*w 2 = (1-v 1)*v 2 := congrFun h 2
  have h3 : w 1*w 3 = v 1*v 3 := congrFun h 3
  have hd := sub_ne_zero.mpr hw.2
  have hs := (hw.1 2).1.ne'
  have ht := (hw.1 3).1.ne'
  have e1 : (w 0-w 1)*w 2 = (v 0-v 1)*v 2 := by linarith
  have e2 : (w 0-w 1)*w 3 = (v 0-v 1)*v 3 := by linarith
  have e3 : (w 0-w 1)*w 2*w 3 = (v 0-v 1)*v 2*v 3 := by
    linear_combination (1-w 0)*w 2*e2 + w 0*w 3*e1 + (v 0-v 1)*v 3*h0+(v 0-v 1)*v 2*h1
  have s2 : w 2 = v 2 := by
    apply mul_left_cancel₀ (mul_ne_zero hd ht)
    linear_combination e3 - v 2*e2
  have s3 : w 3 = v 3 := by
    apply mul_left_cancel₀ (mul_ne_zero hd hs)
    linear_combination e3 - v 3*e1
  rw [← s3] at h1 h3
  have s0 := mul_right_cancel₀ ht h1
  have s1 := mul_right_cancel₀ ht h3
  funext i; fin_cases i <;> assumption

/-- The line through `x` and `y` separates the corner `a` from `b` and `c`: it meets the two
sides at `a` in inner points. -/
def sep (a b c : Plane) (q : Plane × Plane) : Prop :=
  dt q.1 q.2 a * dt q.1 q.2 b < 0 ∧ dt q.1 q.2 a * dt q.1 q.2 c < 0

lemma dt_Φ (w : Fin 4 → ℝ) (z : Plane) : dt (pts (Φ w)).1 (pts (Φ w)).2 z =
    (w 0-w 1)*(w 2*z 1+w 3*z 0-w 2*w 3) := by
  change (((1-w 1)*w 2)-((1-w 0)*w 2))*(z 1-w 0*w 3)-(w 1*w 3-w 0*w 3)*(z 0-(1-w 0)*w 2) = _
  ring

/-- The image of `Φ`: the pairs of points with positive coordinates in the triangle whose line
meets both sides at `0` in inner points. -/
lemma image_Φ : Φ '' C = {v | (∀ i, 0 < v i) ∧ (pts v).1 ∈ T ∧ (pts v).2 ∈ T ∧
    sep 0 !₂[1,0] !₂[0,1] (pts v)} := by
  ext v
  constructor
  · rintro ⟨w,⟨hw,hne⟩,rfl⟩
    have h0 := hw 0; have h1 := hw 1; have h2 := hw 2; have h3 := hw 3
    have hd : 0 < (w 0-w 1)^2 := by have := sub_ne_zero.mpr hne; positivity
    have g0 : 0 < 1-w 0 := by linarith [h0.2]
    have g1 : 0 < 1-w 1 := by linarith [h1.2]
    have p0 := h0.1; have p1 := h1.1; have p2 := h2.1; have p3 := h3.1
    have q0 : 0 < (1-w 0)*w 2 := by positivity
    have q1 : 0 < w 0*w 3 := by positivity
    have q2 : 0 < (1-w 1)*w 2 := by positivity
    have q3 : 0 < w 1*w 3 := by positivity
    refine ⟨fun i => by fin_cases i <;> assumption,mem_T.mpr ⟨q0.le,q1.le,?_⟩,
      mem_T.mpr ⟨q2.le,q3.le,?_⟩,?_,?_⟩
    · change (1-w 0)*w 2+w 0*w 3 ≤ 1
      nlinarith [h2.2,h3.2]
    · change (1-w 1)*w 2+w 1*w 3 ≤ 1
      nlinarith [h2.2,h3.2]
    · rw [dt_Φ,dt_Φ]
      simp only [PiLp.zero_apply,Matrix.cons_val_zero,Matrix.cons_val_one,mul_zero,mul_one]
      have : 0 < (w 0-w 1)^2*(w 2*w 3*(w 3*(1-w 2))) := by
        have : 0 < 1-w 2 := by linarith [h2.2]
        positivity
      linarith
    · rw [dt_Φ,dt_Φ]
      simp only [PiLp.zero_apply,Matrix.cons_val_zero,Matrix.cons_val_one,mul_zero,mul_one]
      have : 0 < (w 0-w 1)^2*(w 2*w 3*(w 2*(1-w 3))) := by
        have : 0 < 1-w 3 := by linarith [h3.2]
        positivity
      linarith
  · rintro ⟨hv,-,-,h1,h2⟩
    let a := dt (pts v).1 (pts v).2 0
    let b := dt (pts v).1 (pts v).2 !₂[1,0]
    let c := dt (pts v).1 (pts v).2 !₂[0,1]
    change a*b < 0 at h1
    change a*c < 0 at h2
    have ea : a = v 0*v 3-v 1*v 2 := by
      change (v 2-v 0)*(0-v 1)-(v 3-v 1)*(0-v 0) = _; ring
    have eb : b = (v 2-v 0)*(-v 1)-(v 3-v 1)*(1-v 0) := by
      change (v 2-v 0)*(0-v 1)-(v 3-v 1)*(1-v 0) = _; ring
    have ec : c = (v 2-v 0)*(1-v 1)-(v 3-v 1)*(-v 0) := by
      change (v 2-v 0)*(1-v 1)-(v 3-v 1)*(0-v 0) = _; ring
    have ha : a ≠ 0 := by rintro h; rw [h,zero_mul] at h1; exact lt_irrefl _ h1
    have hs : 0 < a/(a-b) ∧ a/(a-b) < 1 := by
      have h3 : 0 < a*(a-b) := by nlinarith [mul_self_nonneg a]
      have h4 : a-b ≠ 0 := by rintro h; rw [h,mul_zero] at h3; exact lt_irrefl _ h3
      have h5 : 0 < (a-b)^2 := by positivity
      rw [show a/(a-b) = a*(a-b)/(a-b)^2 by field_simp]
      exact ⟨div_pos h3 h5,(div_lt_one h5).mpr (by nlinarith [mul_self_nonneg b,mul_self_pos.mpr (show b ≠ 0 by rintro h; rw [h,mul_zero] at h1; exact lt_irrefl _ h1)])⟩
    have ht : 0 < a/(a-c) ∧ a/(a-c) < 1 := by
      have h3 : 0 < a*(a-c) := by nlinarith [mul_self_nonneg a]
      have h4 : a-c ≠ 0 := by rintro h; rw [h,mul_zero] at h3; exact lt_irrefl _ h3
      have h5 : 0 < (a-c)^2 := by positivity
      rw [show a/(a-c) = a*(a-c)/(a-c)^2 by field_simp]
      exact ⟨div_pos h3 h5,(div_lt_one h5).mpr (by nlinarith [mul_self_nonneg c,mul_self_pos.mpr (show c ≠ 0 by rintro h; rw [h,mul_zero] at h2; exact lt_irrefl _ h2)])⟩
    have hab : a-b ≠ 0 := by rintro h; rw [h,div_zero] at hs; exact lt_irrefl _ hs.1
    have hac : a-c ≠ 0 := by rintro h; rw [h,div_zero] at ht; exact lt_irrefl _ ht.1
    -- the equation of the line at the two points
    have l1 : v 0*(a-b)+v 1*(a-c) = a := by rw [ea,eb,ec]; ring
    have l2 : v 2*(a-b)+v 3*(a-c) = a := by rw [ea,eb,ec]; ring
    have m1 : 1-v 1/(a/(a-c)) = v 0/(a/(a-b)) := by field_simp; linarith
    have m2 : 1-v 3/(a/(a-c)) = v 2/(a/(a-b)) := by field_simp; linarith
    have r0 := div_pos (hv 0) hs.1
    have r1 := div_pos (hv 1) ht.1
    have r2 := div_pos (hv 2) hs.1
    have r3 := div_pos (hv 3) ht.1
    refine ⟨![v 1/(a/(a-c)),v 3/(a/(a-c)),a/(a-b),a/(a-c)],⟨?_,?_⟩,?_⟩
    · intro i
      fin_cases i
      · exact ⟨r1,by change v 1/(a/(a-c)) < 1; linarith⟩
      · exact ⟨r3,by change v 3/(a/(a-c)) < 1; linarith⟩
      · exact hs
      · exact ht
    · change v 1/(a/(a-c)) ≠ v 3/(a/(a-c))
      intro h
      have h13 : v 1 = v 3 := by
        have := congrArg (· * (a/(a-c))) h
        simpa only [div_mul_cancel₀ _ ht.1.ne'] using this
      have h02 : v 0 = v 2 := by
        have : v 0/(a/(a-b)) = v 2/(a/(a-b)) := by rw [← m1,← m2,h]
        have := congrArg (· * (a/(a-b))) this
        simpa only [div_mul_cancel₀ _ hs.1.ne'] using this
      apply ha; rw [ea,h13,h02]; ring
    · funext i
      fin_cases i
      · change (1-v 1/(a/(a-c)))*(a/(a-b)) = v 0
        rw [m1,div_mul_cancel₀ _ hs.1.ne']
      · exact div_mul_cancel₀ _ ht.1.ne'
      · change (1-v 3/(a/(a-c)))*(a/(a-b)) = v 2
        rw [m2,div_mul_cancel₀ _ hs.1.ne']
      · exact div_mul_cancel₀ _ ht.1.ne'

/-- `F(1-F)` for two points on the line through `(s,0)` and `(0,t)`. -/
lemma share_Φ {w : Fin 4 → ℝ} (hw : w ∈ C) :
    share T (pts (Φ w)).1 (pts (Φ w)).2 * (1 - share T (pts (Φ w)).1 (pts (Φ w)).2) =
      w 2*w 3*(1-w 2*w 3) := by
  obtain ⟨h,hne⟩ := hw
  have h2 := h 2; have h3 := h 3
  have part (x y : Plane) (k : ℝ) (hk : 0 < k)
      (e : ∀ z, dt x y z = -k*(w 2*z 1+w 3*z 0-w 2*w 3)) : share T x y = w 2*w 3 := by
    have e1 : T ∩ {z | 0 < dt x y z} =
        {z : Plane | 0 ≤ z 0 ∧ 0 ≤ z 1 ∧ w 3*z 0 + w 2*z 1 < w 2*w 3} := by
      ext z
      simp only [mem_inter_iff,mem_T,mem_ofPred_eq,e]
      constructor
      · rintro ⟨⟨a,b,_⟩,d⟩
        refine ⟨a,b,?_⟩
        by_contra hh
        nlinarith
      · rintro ⟨a,b,d⟩
        have hp : 0 < w 2*w 3 := mul_pos h2.1 h3.1
        refine ⟨⟨a,b,?_⟩,by nlinarith⟩
        have q1 : w 2*w 3*z 0 ≤ w 3*z 0 := by
          have := mul_nonneg h3.1.le a
          nlinarith [h2.2]
        have q2 : w 2*w 3*z 1 ≤ w 2*z 1 := by
          have := mul_nonneg h2.1.le b
          nlinarith [h3.2]
        have : w 2*w 3*(z 0+z 1) < w 2*w 3*1 := by linarith
        exact (lt_of_mul_lt_mul_left this hp.le).le
    rw [share,e1,cut h2.1 h3.1,A_T]; ring
  rcases lt_or_gt_of_ne hne with hd|hd
  · rw [part _ _ (w 1-w 0) (sub_pos.mpr hd) (fun z => by rw [dt_Φ]; ring)]
  · rw [share_symm isBody_T interior_T,
      part _ _ (w 0-w 1) (sub_pos.mpr hd) (fun z => by rw [dt_swap,dt_Φ]; ring)]

lemma measurableSet_sep (a b c : Plane) : MeasurableSet {q | sep a b c q} := by
  have h (p : Plane) : Continuous fun q : Plane × Plane => dt q.1 q.2 p := by unfold dt; fun_prop
  exact ((isOpen_lt ((h a).mul (h b)) continuous_const).inter
    (isOpen_lt ((h a).mul (h c)) continuous_const)).measurableSet

/-- Step 2: the pairs whose line meets the two sides at `0` in the inner points `(s,0)` and
`(0,t)`. The function `g` depends on `s` and `t`, as in the text. -/
lemma corner {h : Plane × Plane → ℝ≥0∞} (hh : Measurable h) {g : ℝ → ℝ → ℝ≥0∞}
    (hg : ∀ w ∈ C, h (pts (Φ w)) = g (w 2) (w 3)) (hgm : Measurable fun q : ℝ × ℝ => g q.1 q.2) :
    ∫⁻ q in T ×ˢ T ∩ {q | sep 0 !₂[1,0] !₂[0,1] q}, h q =
      (∫⁻ α in Ioo 0 1, ∫⁻ β in Ioo 0 1, ENNReal.ofReal |α-β|) *
        ∫⁻ s in Ioo 0 1, ∫⁻ t in Ioo 0 1, ENNReal.ofReal (s*t) * g s t := by
  have hTm := isBody_T.measurableSet
  have hS := (hTm.prod hTm).inter (measurableSet_sep 0 !₂[1,0] !₂[0,1])
  rw [← mp_pts.setLIntegral_comp_preimage hS hh]
  have e1 : (pts ⁻¹' (T ×ˢ T ∩ {q | sep 0 !₂[1,0] !₂[0,1] q}) : Set (Fin 4 → ℝ)) =ᵐ[volume]
      Φ '' C := by
    have hae : ∀ᵐ v : Fin 4 → ℝ, ∀ i, v i ≠ 0 := by
      rw [ae_all_iff]
      intro i
      exact (Measure.quasiMeasurePreserving_eval (μ := fun _ : Fin 4 => (volume : Measure ℝ)) i).ae
        (volume.ae_ne 0)
    filter_upwards [hae] with v hv
    change ((pts v).1 ∈ T ∧ (pts v).2 ∈ T) ∧ sep 0 !₂[1,0] !₂[0,1] (pts v) ↔ v ∈ Φ '' C
    rw [image_Φ]
    constructor
    · rintro ⟨⟨h1,h2⟩,h3⟩
      refine ⟨fun i => ?_,h1,h2,h3⟩
      have a := mem_T.mp h1; have b := mem_T.mp h2
      fin_cases i
      · exact lt_of_le_of_ne a.1 (hv 0).symm
      · exact lt_of_le_of_ne a.2.1 (hv 1).symm
      · exact lt_of_le_of_ne b.1 (hv 2).symm
      · exact lt_of_le_of_ne b.2.1 (hv 3).symm
    · rintro ⟨_,h1,h2,h3⟩; exact ⟨⟨h1,h2⟩,h3⟩
  rw [setLIntegral_congr e1,lintegral_image_eq_lintegral_abs_det_fderiv_mul volume measurableSet_C
    (fun w _ => (hasFDerivAt_Φ w).hasFDerivWithinAt) injOn_Φ]
  let G : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞ := fun q =>
    ENNReal.ofReal |q.1.1-q.1.2| * (ENNReal.ofReal (q.2.1*q.2.2) * g q.2.1 q.2.2)
  have hG : Measurable G :=
    (ENNReal.continuous_ofReal.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
      |q.1.1-q.1.2|)).measurable.mul ((by fun_prop : Measurable fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
      ENNReal.ofReal (q.2.1*q.2.2)).mul (mcomp hgm measurable_snd))
  let B : Set ((ℝ × ℝ) × (ℝ × ℝ)) := (Ioo 0 1 ×ˢ Ioo 0 1) ×ˢ (Ioo 0 1 ×ˢ Ioo 0 1)
  have hB : MeasurableSet B := (measurableSet_Ioo.prod measurableSet_Ioo).prod
    (measurableSet_Ioo.prod measurableSet_Ioo)
  have e2 : ∫⁻ w in C, ENNReal.ofReal
      |(LinearMap.toContinuousLinearMap (Matrix.toLin' (J w))).det| * h (pts (Φ w)) =
      ∫⁻ w in (fun w : Fin 4 → ℝ => ((w 0,w 1),(w 2,w 3))) ⁻¹' B, G ((w 0,w 1),(w 2,w 3)) := by
    rw [← lintegral_indicator measurableSet_C,← lintegral_indicator (mp_four.measurable hB)]
    apply lintegral_congr
    intro w
    by_cases hw : w ∈ C
    · have hw' : w ∈ (fun w : Fin 4 → ℝ => ((w 0,w 1),(w 2,w 3))) ⁻¹' B :=
        ⟨⟨hw.1 0,hw.1 1⟩,⟨hw.1 2,hw.1 3⟩⟩
      rw [indicator_of_mem hw,indicator_of_mem hw',det_J,hg w hw,abs_mul,
        abs_of_pos (mul_pos (hw.1 2).1 (hw.1 3).1),ENNReal.ofReal_mul
          (mul_pos (hw.1 2).1 (hw.1 3).1).le]
      simp only [G]; ring
    · rw [indicator_of_notMem hw]
      by_cases hw' : w ∈ (fun w : Fin 4 → ℝ => ((w 0,w 1),(w 2,w 3))) ⁻¹' B
      · rw [indicator_of_mem hw']
        have h01 : w 0 = w 1 := by
          by_contra hne
          apply hw
          refine ⟨fun i => ?_,hne⟩
          fin_cases i
          exacts [hw'.1.1,hw'.1.2,hw'.2.1,hw'.2.2]
        simp [G,h01]
      · rw [indicator_of_notMem hw']
  rw [e2,mp_four.setLIntegral_comp_preimage hB hG]
  have h12 : Measurable fun q : ℝ × ℝ => ENNReal.ofReal |q.1-q.2| :=
    (ENNReal.continuous_ofReal.comp (by fun_prop : Continuous fun q : ℝ × ℝ => |q.1-q.2|)).measurable
  have h34 : Measurable fun q : ℝ × ℝ => ENNReal.ofReal (q.1*q.2) * g q.1 q.2 :=
    (by fun_prop : Measurable fun q : ℝ × ℝ => ENNReal.ofReal (q.1*q.2)).mul hgm
  have r2 : (volume : Measure (ℝ × ℝ)).restrict (Ioo 0 1 ×ˢ Ioo 0 1) =
      (volume.restrict (Ioo 0 1)).prod (volume.restrict (Ioo 0 1)) := by
    rw [Measure.volume_eq_prod,Measure.prod_restrict]
  have r4 : (volume : Measure ((ℝ × ℝ) × (ℝ × ℝ))).restrict B =
      (volume.restrict (Ioo 0 1 ×ˢ Ioo 0 1)).prod (volume.restrict (Ioo 0 1 ×ˢ Ioo 0 1)) := by
    rw [Measure.volume_eq_prod (ℝ × ℝ) (ℝ × ℝ),Measure.prod_restrict]
  rw [r4,lintegral_prod_mul h12.aemeasurable h34.aemeasurable,r2,lintegral_prod _ h12.aemeasurable,
    lintegral_prod _ h34.aemeasurable]

/-! ### Step 3 -/

lemma int_diff : ∫⁻ α in Ioo (0:ℝ) 1, ∫⁻ β in Ioo (0:ℝ) 1, ENNReal.ofReal |α-β| =
    ENNReal.ofReal (1/3) := by
  have inner (α : ℝ) (h : α ∈ Icc (0:ℝ) 1) : ∫⁻ β in Ioo (0:ℝ) 1, ENNReal.ofReal |α-β| =
      ENNReal.ofReal ((α^2+(1-α)^2)/2) := by
    rw [setLIntegral_congr Ioo_ae_eq_Icc,Santalo.ofReal_interval zero_le_one (by fun_prop)
      (fun _ _ => abs_nonneg _)]
    congr 1
    have hc : Continuous fun β : ℝ => |α-β| := by fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := α)
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
    have e1 : ∫ β in (0:ℝ)..α, |α-β| = ∫ β in (0:ℝ)..α, (α-β) := by
      apply intervalIntegral.integral_congr
      intro β hβ
      rw [uIcc_of_le h.1] at hβ
      exact abs_of_nonneg (by linarith [hβ.2])
    have e2 : ∫ β in α..1, |α-β| = ∫ β in α..1, (β-α) := by
      apply intervalIntegral.integral_congr
      intro β hβ
      rw [uIcc_of_le h.2] at hβ
      simp only
      rw [abs_sub_comm]; exact abs_of_nonneg (by linarith [hβ.1])
    rw [e1,e2,intervalIntegral.integral_sub (by simp) (by simp),
      intervalIntegral.integral_sub (by simp) (by simp)]
    simp only [intervalIntegral.integral_const,integral_id,smul_eq_mul]
    ring
  rw [setLIntegral_congr Ioo_ae_eq_Icc,setLIntegral_congr_fun measurableSet_Icc inner,
    Santalo.ofReal_interval zero_le_one (by fun_prop) (fun x _ => by positivity)]
  congr 1
  rw [intervalIntegral.integral_div,intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_comp_sub_left (fun x => x^2),integral_pow,integral_pow]
  norm_num

lemma int_st : ∫⁻ s in Ioo (0:ℝ) 1, ∫⁻ t in Ioo (0:ℝ) 1, ENNReal.ofReal (s*t) *
    ENNReal.ofReal (s*t*(1-s*t)) = ENNReal.ofReal (7/144) := by
  have inner (s : ℝ) (h : s ∈ Icc (0:ℝ) 1) : ∫⁻ t in Ioo (0:ℝ) 1, ENNReal.ofReal (s*t) *
      ENNReal.ofReal (s*t*(1-s*t)) = ENNReal.ofReal (s^2*(1/3)-s^3*(1/4)) := by
    have e : ∀ t ∈ Icc (0:ℝ) 1, ENNReal.ofReal (s*t) * ENNReal.ofReal (s*t*(1-s*t)) =
        ENNReal.ofReal (s^2*t^2-s^3*t^3) := fun t ht => by
      rw [← ENNReal.ofReal_mul (mul_nonneg h.1 ht.1)]; congr 1; ring
    rw [setLIntegral_congr Ioo_ae_eq_Icc,setLIntegral_congr_fun measurableSet_Icc e,
      Santalo.ofReal_interval zero_le_one (by fun_prop)]
    · congr 1
      rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul,integral_pow,integral_pow]
      norm_num
    · intro t ht
      have h1 : s*t ≤ 1 := by nlinarith [h.1,h.2,ht.1,ht.2]
      have h0 : 0 ≤ s*t := mul_nonneg h.1 ht.1
      have : s^2*t^2-s^3*t^3 = (s*t)^2*(1-s*t) := by ring
      rw [this]; exact mul_nonneg (sq_nonneg _) (by linarith)
  rw [setLIntegral_congr Ioo_ae_eq_Icc,setLIntegral_congr_fun measurableSet_Icc inner,
    Santalo.ofReal_interval zero_le_one (by fun_prop)]
  · congr 1
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),intervalIntegral.integral_mul_const,
      intervalIntegral.integral_mul_const,integral_pow,integral_pow]
    norm_num
  · intro s h
    have : s^2*(1/3)-s^3*(1/4) = s^2*(1/3-s/4) := by ring
    rw [this]; exact mul_nonneg (sq_nonneg _) (by linarith [h.2])

/-- `F(1-F)` as a function with values in `[0,∞]`. -/
def H (q : Plane × Plane) : ℝ≥0∞ := ENNReal.ofReal (share T q.1 q.2 * (1 - share T q.1 q.2))

lemma measurable_H : Measurable H := by
  have hs := measurable_share isBody_T interior_T
  exact (hs.mul (measurable_const.sub hs)).ennreal_ofReal

/-- The contribution of the two sides at the corner `0`. -/
lemma corner_zero : ∫⁻ q in {q | sep 0 !₂[1,0] !₂[0,1] q}, H q ∂((ν T).prod (ν T)) =
    ENNReal.ofReal (7/108) := by
  have hT := isBody_T.measurableSet
  have hν : (ν T).prod (ν T) = (4 : ℝ≥0∞) • volume.restrict (T ×ˢ T) := by
    have h2 : (volume T)⁻¹ = 2 := by
      rw [volume_T,← ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
    rw [ν,ProbabilityTheory.cond,h2,Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,
      Measure.volume_eq_prod,Measure.prod_restrict]
    norm_num
  have hs := measurableSet_sep 0 !₂[1,0] !₂[0,1]
  rw [hν,Measure.restrict_smul,lintegral_smul_measure,Measure.restrict_restrict hs,inter_comm,
    corner measurable_H (g := fun s t => ENNReal.ofReal (s*t*(1-s*t)))
      (fun w hw => congrArg ENNReal.ofReal (share_Φ hw)) (by fun_prop),int_diff,int_st,smul_eq_mul,
    ← ENNReal.ofReal_mul (by norm_num),show (4:ℝ≥0∞) = ENNReal.ofReal 4 by simp,
    ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

/-- The affine maps that permute the corners show that each pair of sides contributes the
same. -/
lemma corner_other (φ : Plane ≃ᵃ[ℝ] Plane) (hφ : φ '' T = T) (a b c : Plane) :
    ∫⁻ q in {q | sep (φ a) (φ b) (φ c) q}, H q ∂((ν T).prod (ν T)) =
      ∫⁻ q in {q | sep a b c q}, H q ∂((ν T).prod (ν T)) := by
  have hm := (continuous_affine φ).measurable
  have hp : Measurable fun q : Plane × Plane => (φ q.1,φ q.2) :=
    (hm.comp measurable_fst).prodMk (hm.comp measurable_snd)
  have h := pair_image φ isBody_T interior_T
  rw [hφ] at h
  conv_lhs => rw [← h]
  rw [setLIntegral_map (measurableSet_sep _ _ _) measurable_H hp]
  have e : (fun q : Plane × Plane => (φ q.1,φ q.2)) ⁻¹' {q | sep (φ a) (φ b) (φ c) q} =
      {q | sep a b c q} := by
    ext q
    have hd := factor_ne φ
    simp only [mem_preimage,mem_ofPred_eq,sep]
    rw [dt_affine,dt_affine φ q.1 q.2 b,dt_affine φ q.1 q.2 c]
    generalize dt (φ 0) (φ !₂[1,0]) (φ !₂[0,1]) = k at hd
    have hk : 0 < k^2 := by positivity
    have g (x y : ℝ) : k*x*(k*y) < 0 ↔ x*y < 0 := by
      rw [show k*x*(k*y) = k^2*(x*y) by ring]
      constructor
      · intro h; by_contra hh; nlinarith
      · intro h; nlinarith
    rw [g,g]
  rw [e]
  apply lintegral_congr
  intro q
  have := share_image φ isBody_T interior_T q.1 q.2
  rw [hφ] at this
  simp only [H,this]

lemma image_T {φ : Plane ≃ᵃ[ℝ] Plane}
    (h : φ '' {0,!₂[1,0],!₂[0,1]} = ({0,!₂[1,0],!₂[0,1]} : Set Plane)) : φ '' T = T := by
  have := φ.toAffineMap.image_convexHull {0,!₂[1,0],!₂[0,1]}
  change φ '' T = convexHull ℝ (φ '' _) at this
  rw [this,h]; rfl

/-- Almost no line through two points of `T` contains a given point. -/
lemma ae_corner (p : Plane) : ∀ᵐ q ∂((ν T).prod (ν T)), dt q.1 q.2 p ≠ 0 := by
  have := prob_ν isBody_T interior_T
  have hs : MeasurableSet {q : Plane × Plane | dt q.1 q.2 p = 0} :=
    (isClosed_eq (by unfold dt; fun_prop : Continuous fun q : Plane × Plane => dt q.1 q.2 p)
      continuous_const).measurableSet
  suffices h : ((ν T).prod (ν T)) {q : Plane × Plane | dt q.1 q.2 p = 0} = 0 from
    measure_eq_zero_iff_ae_notMem.mp h
  apply (Measure.measure_prod_null hs).mpr
  have hx : ∀ᵐ x ∂(ν T), x ≠ p := abs_ν.ae_le (volume.ae_ne p)
  filter_upwards [hx] with x hx
  have e : Prod.mk x ⁻¹' {q : Plane × Plane | dt q.1 q.2 p = 0} = {z | dt p x z = 0} := by
    ext z
    simp only [mem_preimage,mem_ofPred_eq]
    rw [show dt x z p = dt p x z by unfold dt; ring]
  rw [e]; exact abs_ν (volume_line hx.symm)

open Classical in
/-- The three numbers belong to the corners. They are not all of the same sign, because the line
meets the triangle. -/
lemma one_corner {a b c w r s : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hw : 0 ≤ w)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (h1 : w+r+s = 1) (h : w*a+r*b+s*c = 0) (x : ℝ≥0∞) :
    x = (if a*b < 0 ∧ a*c < 0 then x else 0) + (if b*a < 0 ∧ b*c < 0 then x else 0) +
      (if c*b < 0 ∧ c*a < 0 then x else 0) := by
  have pos (a b c : ℝ) (h : w*a+r*b+s*c = 0) : ¬ (0 < a ∧ 0 < b ∧ 0 < c) := by
    rintro ⟨x,y,z⟩
    have k1 := mul_nonneg hw x.le; have k2 := mul_nonneg hr y.le; have k3 := mul_nonneg hs z.le
    have l1 := (mul_eq_zero.mp (show w*a = 0 by linarith)).resolve_right x.ne'
    have l2 := (mul_eq_zero.mp (show r*b = 0 by linarith)).resolve_right y.ne'
    have l3 := (mul_eq_zero.mp (show s*c = 0 by linarith)).resolve_right z.ne'
    linarith
  have p1 := pos a b c h
  have p2 := pos (-a) (-b) (-c) (by linarith)
  rw [neg_pos,neg_pos,neg_pos] at p2
  rcases lt_or_gt_of_ne ha with ta|ta <;> rcases lt_or_gt_of_ne hb with tb|tb <;>
  rcases lt_or_gt_of_ne hc with tc|tc <;>
  simp_all [mul_neg_iff,ta.not_gt,tb.not_gt,tc.not_gt]

/-- Almost every line through two points of `T` separates exactly one corner. -/
lemma ae_sep : ∀ᵐ q ∂((ν T).prod (ν T)), H q =
    {q | sep 0 !₂[1,0] !₂[0,1] q}.indicator H q + {q | sep !₂[1,0] 0 !₂[0,1] q}.indicator H q +
      {q | sep !₂[0,1] !₂[1,0] 0 q}.indicator H q := by
  have := prob_ν isBody_T interior_T
  have hT : ∀ᵐ x ∂(ν T), x ∈ T := ae_cond_mem isBody_T.measurableSet
  have h1 : ∀ᵐ q ∂((ν T).prod (ν T)), q.1 ∈ T := Measure.quasiMeasurePreserving_fst.ae hT
  filter_upwards [h1,ae_corner 0,ae_corner !₂[1,0],ae_corner !₂[0,1]] with q hq ha hb hc
  obtain ⟨p0,p1,p2⟩ := mem_T.mp hq
  have rel : (1-q.1 0-q.1 1)*dt q.1 q.2 0 + q.1 0*dt q.1 q.2 !₂[1,0] + q.1 1*dt q.1 q.2 !₂[0,1] = 0 := by
    simp [dt]; ring
  have h3 := one_corner ha hb hc (by linarith) p0 p1 (by ring) rel (H q)
  simp only [indicator,mem_ofPred_eq,sep]
  convert h3 using 1
  have g {p : Prop} (i j : Decidable p) : @ite _ p i (H q) 0 = @ite _ p j (H q) 0 := by
    congr
  exact congrArg₂ _ (congrArg₂ _ (g _ _) (g _ _)) (g _ _)

/-- The mean of `F(1-F)` for a triangle. -/
theorem mean_T : mean T = 7/36 := by
  have hs := measurable_share isBody_T interior_T
  have hF : Measurable fun q : Plane × Plane => share T q.1 q.2 * (1 - share T q.1 q.2) :=
    hs.mul (measurable_const.sub hs)
  have nn (q : Plane × Plane) : 0 ≤ share T q.1 q.2 * (1 - share T q.1 q.2) := by
    obtain ⟨h0,h1⟩ := share_mem isBody_T interior_T q.1 q.2
    exact mul_nonneg h0 (by linarith)
  rw [mean,integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall nn) hF.aestronglyMeasurable]
  change (∫⁻ q, H q ∂_).toReal = _
  obtain ⟨φ,a0,a1,a2⟩ := exists_affine (a := !₂[1,0]) (b := 0) (c := !₂[0,1]) (by simp [dt])
  obtain ⟨ψ,b0,b1,b2⟩ := exists_affine (a := !₂[0,1]) (b := !₂[1,0]) (c := 0) (by simp [dt])
  have hφ : φ '' T = T := image_T (by
    rw [image_insert_eq,image_insert_eq,image_singleton,a0,a1,a2,insert_comm])
  have hψ : ψ '' T = T := image_T (by
    rw [image_insert_eq,image_insert_eq,image_singleton,b0,b1,b2]
    ext z; simp only [mem_insert_iff,mem_singleton_iff]; tauto)
  have c1 := corner_other φ hφ 0 !₂[1,0] !₂[0,1]
  have c2 := corner_other ψ hψ 0 !₂[1,0] !₂[0,1]
  rw [a0,a1,a2,corner_zero] at c1
  rw [b0,b1,b2,corner_zero] at c2
  have m (a b c : Plane) := measurable_H.indicator (measurableSet_sep a b c)
  have m2 : Measurable fun q => {q | sep 0 !₂[1,0] !₂[0,1] q}.indicator H q +
      {q | sep !₂[1,0] 0 !₂[0,1] q}.indicator H q := (m _ _ _).add (m _ _ _)
  rw [lintegral_congr_ae ae_sep,lintegral_add_left m2,
    lintegral_add_left (m _ _ _),lintegral_indicator (measurableSet_sep _ _ _),
    lintegral_indicator (measurableSet_sep _ _ _),lintegral_indicator (measurableSet_sep _ _ _),
    corner_zero,c1,c2,← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num),ENNReal.toReal_ofReal (by norm_num)]
  norm_num

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Fin 4 → Ω → Plane}

/-- Three points that do not lie on a line. -/
lemma dt_ne {a b c : Plane} (h : AffineIndependent ℝ ![a,b,c]) : dt a b c ≠ 0 := by
  intro h0
  rw [affineIndependent_iff] at h
  have key (s t : ℝ) (e : s • (b-a) + t • (c-a) = 0) : s = 0 ∧ t = 0 := by
    have := h Finset.univ ![-(s+t),s,t] (by simp [Fin.sum_univ_three]) (by
      simp only [Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
      rw [← e]; module)
    exact ⟨this 1 (Finset.mem_univ _),this 2 (Finset.mem_univ _)⟩
  unfold dt at h0
  have k1 := key (c 1-a 1) (-(b 1-a 1)) (by
    apply plane_ext <;> simp <;> linarith)
  have k2 := key (c 0-a 0) (-(b 0-a 0)) (by
    apply plane_ext <;> simp <;> linarith)
  have k3 := key 1 0 (by apply plane_ext <;> simp <;> linarith [k1.2,k2.2])
  exact one_ne_zero k3.1

/-- Certifies part (b) of `geo.integral.sylvester.proof`: in a triangle `p(K) = 1/3`. -/
theorem triangle {a b c : Plane} (h : AffineIndependent ℝ ![a,b,c])
    (hU : ∀ i, pdf.IsUniform (X i) (convexHull ℝ {a,b,c}) P volume) (hX : iIndepFun X P) :
    P.real {ω | inner fun i => X i ω} = 1/3 := by
  obtain ⟨φ,h0,h1,h2⟩ := exists_affine (dt_ne h)
  have e : convexHull ℝ {a,b,c} = φ '' T := by
    have := φ.toAffineMap.image_convexHull {0,!₂[1,0],!₂[0,1]}
    change φ '' T = convexHull ℝ (φ '' _) at this
    rw [this,image_insert_eq,image_insert_eq,image_singleton,h0,h1,h2]
  rw [e] at hU
  rw [sides hU hX (isBody_image φ isBody_T) (interior_image φ interior_T),
    mean_image φ isBody_T interior_T,mean_T]
  norm_num

end
end Arche.Lessons.IntegralGeometry.SylvesterTriangle
