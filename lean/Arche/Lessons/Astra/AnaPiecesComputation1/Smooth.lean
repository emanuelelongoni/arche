import Arche.Lessons.Astra.AnaPiecesComputation1.Shared
import Arche.Lessons.Astra.AnaPiecesComputation1.Reference

namespace Arche.Lessons.Astra.AnaPiecesComputation1.Smooth
open Shared MeasureTheory Set
open scoped ContDiff RealInnerProductSpace
noncomputable section


abbrev D := Reference.T

def L (a b : P) : (ℝ × ℝ) →L[ℝ] P :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight a + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight b

lemma L_apply (a b : P) (x : ℝ × ℝ) : L a b x = x.1 • a + x.2 • b := rfl

def F (p q r : P) (x : ℝ × ℝ) := p + L (q-p) (r-p) x

lemma image (p q r : P) : F p q r '' D = tri p q r := by
  apply le_antisymm
  · rintro _ ⟨⟨s,t⟩,⟨hs,ht,h⟩,rfl⟩
    change 0 ≤ s at hs
    change 0 ≤ t at ht
    change s + t ≤ 1 at h
    have e := (convex_convexHull ℝ ({p,q,r} : Set P)).sum_mem (t := Finset.univ)
      (w := ![1-s-t,s,t]) (z := ![p,q,r])
      (by intro i _; fin_cases i <;> simp <;> linarith)
      (by simp [Fin.sum_univ_succ])
      (by intro i _; apply subset_convexHull; fin_cases i <;> simp)
    simp [Fin.sum_univ_succ] at e
    rw [show F p q r (s,t) = (1-s-t) • p + (s • q + t • r) by simp [F,L_apply]; module]
    exact e
  · apply convexHull_min
    · rintro x (rfl|rfl|rfl)
      · exact ⟨(0,0),by simp [D,Reference.T],by simp [F,L_apply]⟩
      · exact ⟨(1,0),by simp [D,Reference.T],by simp [F,L_apply]⟩
      · exact ⟨(0,1),by simp [D,Reference.T],by simp [F,L_apply]⟩
    · rintro _ ⟨x,⟨x₀,x₁,x₂⟩,rfl⟩ _ ⟨y,⟨y₀,y₁,y₂⟩,rfl⟩ a b ha hb hab
      refine ⟨a • x + b • y, ?_, ?_⟩
      · change 0 ≤ a*x.1 + b*y.1 ∧ 0 ≤ a*x.2 + b*y.2 ∧
          a*x.1 + b*y.1 + (a*x.2 + b*y.2) ≤ 1
        refine ⟨by positivity,by positivity,?_⟩
        linarith [mul_le_mul_of_nonneg_left x₂ ha,mul_le_mul_of_nonneg_left y₂ hb]
      · simp only [F,map_add,map_smul]
        rw [smul_add,smul_add,add_add_add_comm,← add_smul,hab,one_smul]


/-- The affine change of variables is invertible as the triangle has interior. -/
lemma bij {p q r : P} (hi : (interior (tri p q r)).Nonempty) :
    Function.Bijective (L (q-p) (r-p)) := by
  let l := (L (q-p) (r-p)).toLinearMap
  have sur : Function.Surjective l := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_nonempty_interior'
    let U := (fun x : P => p+x) ⁻¹' interior (tri p q r)
    have op : IsOpen U := isOpen_interior.preimage (by fun_prop)
    obtain ⟨x,hx⟩ := hi
    have hm : x-p ∈ U := by simpa [U] using hx
    refine ⟨x-p,interior_maximal (show U ⊆ (l.range : Set P) from ?_) op hm⟩
    intro y hy
    have e : p+y ∈ tri p q r := interior_subset hy
    rw [← image] at e
    obtain ⟨z,_,hz⟩ := e
    exact ⟨z,add_left_cancel hz⟩
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [P,Module.finrank_prod]) (f := l)).mpr sur,sur⟩

lemma change_of_variables {p q r : P} (hi : (interior (tri p q r)).Nonempty) :
    ∃ c : ℝ, 0 < c ∧ ∀ f : P → ℝ, (∫ x in D, f (F p q r x)) =
      c * ∫ y in tri p q r, f y := by
  let e := (LinearEquiv.ofBijective (L (q-p) (r-p)).toLinearMap (bij hi)).toContinuousLinearEquiv
  let μ : Measure P := Measure.map e volume
  have : μ.IsAddHaarMeasure := e.isAddHaarMeasure_map volume
  let c := Measure.addHaarScalarFactor μ volume
  refine ⟨c, Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ volume, fun f => ?_⟩
  have em : MeasurableEmbedding (F p q r) :=
    ((Homeomorph.addLeft p).measurableEmbedding.comp e.toHomeomorph.measurableEmbedding)
  have he : Measure.map (F p q r) volume = μ := by
    change Measure.map ((fun y => p+y) ∘ e) volume = μ
    rw [← Measure.map_map (by fun_prop) e.continuous.measurable,map_add_left_eq_self]
  have h := em.setIntegral_map (μ := volume) f (tri p q r)
  have hp : F p q r ⁻¹' tri p q r = D := by
    rw [← image,preimage_image_eq _ em.injective]
  rw [hp,he,Measure.isAddLeftInvariant_eq_smul μ volume,
    Measure.restrict_smul,integral_smul_nnreal_measure] at h
  exact h.symm


variable {u : P → ℝ}

lemma grad_smooth (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (gradient u) :=
  (InnerProductSpace.toDual ℝ P).symm.toContinuousLinearEquiv.contDiff.comp
    (hu.fderiv_right (by simp))

def err (u : P → ℝ) (p q : P) (x : P) := ⟪gradient u x,q-p⟫ - (u q-u p)

lemma err_smooth (hu : ContDiff ℝ ∞ u) (p q : P) : ContDiff ℝ ∞ (err u p q) :=
  ((grad_smooth hu).inner ℝ contDiff_const).sub contDiff_const

lemma mean_zero (hu : ContDiff ℝ ∞ u) (p q r : P) :
    (∫ t in (0:ℝ)..1, err u p q (F p q r (t,0))) = 0 := by
  let g := fun t : ℝ => p+t • (q-p)
  have dg (t : ℝ) : HasDerivAt g (q-p) t := by
    simpa [g] using ((hasDerivAt_id' t).smul_const (q-p)).const_add p
  have d (t : ℝ) : HasDerivAt (fun s => u (g s) - s * (u q-u p))
      (err u p q (F p q r (t,0))) t := by
    have hd := ((hu.differentiable (by simp) (g t)).hasFDerivAt.comp_hasDerivAt t (dg t)).sub
      ((hasDerivAt_id' t).mul_const (u q-u p))
    simpa [err,F,L_apply,g,inner_gradient_left,Function.comp_def] using! hd
  have ct : Continuous (fun t : ℝ => err u p q (F p q r (t,0))) := by
    apply (err_smooth hu p q).continuous.comp (f := fun t => F p q r (t,0))
    unfold F
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t) (ct.intervalIntegrable _ _)]
  simp [g]

lemma derivative (hu : ContDiff ℝ ∞ u) (p q x z : P) :
    fderiv ℝ (err u p q) x z = ⟪fderiv ℝ (gradient u) x z, q-p⟫ := by
  have hg := ((grad_smooth hu).differentiable (by simp) x).hasFDerivAt
  have hd := (hg.inner ℝ (hasFDerivAt_const (q-p) x)).sub_const (u q-u p)
  unfold err
  rw [hd.fderiv]
  simp

lemma component (hu : ContDiff ℝ ∞ u) (i : Fin 2) (x z : P) :
    (fderiv ℝ (gradient u) x z) i = ⟪row u i x, z⟫ := by
  have hg := ((grad_smooth hu).differentiable (by simp) x).hasFDerivAt
  have d := (EuclideanSpace.proj i).hasFDerivAt.comp x hg
  unfold row
  rw [inner_gradient_left]
  exact (DFunLike.congr_fun d.fderiv z).symm


def massDensity (u : P → ℝ) (x : P) := ∑ i, ‖row u i x‖ ^ 2

lemma row_smooth (hu : ContDiff ℝ ∞ u) (i : Fin 2) : ContDiff ℝ ∞ (row u i) :=
  grad_smooth ((EuclideanSpace.proj i : P →L[ℝ] ℝ).contDiff.comp (grad_smooth hu))

lemma bound (hu : ContDiff ℝ ∞ u) (p q x z : P) (h : ℝ) (hz : ‖z‖ ≤ h) :
    (fderiv ℝ (err u p q) x z)^2 ≤ h^2 * ‖q-p‖^2 * massDensity u x := by
  have g : ‖fderiv ℝ (gradient u) x z‖^2 ≤ massDensity u x * h^2 := by
    rw [EuclideanSpace.norm_sq_eq,massDensity,Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [component hu,Real.norm_eq_abs,← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left hz (norm_nonneg _))) _
  rw [derivative hu,← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2).trans ?_
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_right g (sq_nonneg _)).trans_eq (by ring)

def slopes (u : P → ℝ) (p q r : P) (x : P) :=
  (fderiv ℝ (err u p q) x (q-p))^2 + (fderiv ℝ (err u p q) x (r-p))^2

lemma slopes_bound (hu : ContDiff ℝ ∞ u) (p q r : P) (h : ℝ)
    (hq : ‖q-p‖ ≤ h) (hr : ‖r-p‖ ≤ h) :
    (∫ x in tri p q r, slopes u p q r x) ≤
      2 * h^2 * ‖q-p‖^2 * mass (tri p q r) (row u) := by
  have kt : IsCompact (tri p q r) := (show ({p,q,r} : Set P).Finite by simp).isCompact_convexHull ℝ
  have ct (i : Fin 2) : Continuous (fun x => ‖row u i x‖ ^ 2) := (row_smooth hu i).continuous.norm.pow _
  have hd : Continuous (fderiv ℝ (err u p q)) := (err_smooth hu p q).continuous_fderiv (by simp)
  have cs : Continuous (slopes u p q r) := by unfold slopes; fun_prop
  have cm : Continuous (massDensity u) := continuous_finsetSum _ (fun i _ => ct i)
  have em : mass (tri p q r) (row u) = ∫ x in tri p q r, massDensity u x := by
    unfold mass massDensity
    exact (integral_finsetSum _ (fun i _ => (ct i).continuousOn.integrableOn_compact kt)).symm
  rw [em,← integral_const_mul]
  apply setIntegral_mono_on (cs.continuousOn.integrableOn_compact kt)
    ((continuous_const.mul cm).continuousOn.integrableOn_compact kt) kt.measurableSet
  intro x _
  exact (add_le_add (bound hu p q x _ h hq) (bound hu p q x _ h hr)).trans_eq (by simp only [Pi.mul_apply]; ring)

lemma chain (hu : ContDiff ℝ ∞ u) (p q r : P) (t z : ℝ × ℝ) :
    fderiv ℝ (err u p q ∘ F p q r) t z =
      fderiv ℝ (err u p q) (F p q r t) (L (q-p) (r-p) z) := by
  have hF : HasFDerivAt (F p q r) (L (q-p) (r-p)) t :=
    (L (q-p) (r-p)).hasFDerivAt.const_add p
  have hu' := ((err_smooth hu p q).differentiable (by simp) _).hasFDerivAt.comp t hF
  exact DFunLike.congr_fun hu'.fderiv z

theorem smooth (ref : ∀ (w : ℝ × ℝ → ℝ), ContDiff ℝ ∞ w →
    (∫ r in (0:ℝ)..1, w (r,0)) = 0 →
    (∫ x in D, w x ^ 2) ≤ 20 * ∫ x in D, ((fderiv ℝ w x (1,0))^2 + (fderiv ℝ w x (0,1))^2)) :
    SmoothBound := by
  intro p q r h hi hq hr u hu
  obtain ⟨c,hc,cv⟩ := change_of_variables hi
  have df : ContDiff ℝ ∞ (F p q r) := contDiff_const.add (L _ _).contDiff
  have he := ref (err u p q ∘ F p q r) ((err_smooth hu p q).comp df) (mean_zero hu p q r)
  have e1 : L (q-p) (r-p) (1,0) = q-p := by simp [L_apply]
  have e2 : L (q-p) (r-p) (0,1) = r-p := by simp [L_apply]
  simp only [chain hu,e1,e2] at he
  change (∫ t in D, (err u p q (F p q r t))^2) ≤ 20 * ∫ t in D, slopes u p q r (F p q r t) at he
  rw [cv (fun x => (err u p q x)^2),cv (slopes u p q r),mul_left_comm (20:ℝ)] at he
  have h0 := le_of_mul_le_mul_left he hc
  exact h0.trans ((mul_le_mul_of_nonneg_left (slopes_bound hu p q r h hq hr)
    (by norm_num : (0:ℝ) ≤ 20)).trans_eq (by ring))

end
end Arche.Lessons.Astra.AnaPiecesComputation1.Smooth

