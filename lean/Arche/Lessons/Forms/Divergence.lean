import Mathlib
noncomputable section
open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology ContDiff
namespace Arche.Lessons.Forms.Divergence

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
variable {n : ℕ}

lemma crossings (x v : E n) (hv : ‖v‖ = 1) (r : ℝ) :
    {t : ℝ | ‖x + t • v‖ = r}.Countable := by
  let a := ⟪x,v⟫
  let b := √(r^2 - ‖x‖^2 + a^2)
  apply ((Set.countable_singleton (-a-b)).insert (-a+b)).mono
  intro t ht
  change ‖x + t • v‖ = r at ht
  have H := norm_add_sq_real x (t • v)
  rw [ht,inner_smul_right,norm_smul,hv,Real.norm_eq_abs,mul_one,sq_abs] at H
  have h : (t+a)^2 = r^2 - ‖x‖^2 + a^2 := by unfold a; linarith
  have e : b = |t+a| := by unfold b; rw [← h,Real.sqrt_sq_eq_abs]
  simp only [mem_insert_iff,mem_singleton_iff]
  rcases le_total 0 (t+a) with hp|hp
  · left; rw [e,abs_of_nonneg hp]; ring
  · right; rw [e,abs_of_nonpos hp]; ring

-- Fubini with translated unit segments. After extension by zero,
-- the two endpoint integrals cancel by translation invariance.
lemma slice (v : E n) (hv : ‖v‖ = 1) (r R : ℝ) (G f : E n → ℝ)
    (hc : Continuous G) (hg : Integrable G) (hm : Measurable f) (hi : Integrable f)
    (hd : ∀ x : E n, ‖x‖ ≠ r → ‖x‖ ≠ R →
      HasDerivAt (fun t : ℝ => G (x + t • v)) (f x) 0) : (∫ x, f x) = 0 := by
  let J := Ioc (0:ℝ) 1
  let g := fun (t : ℝ) (x : E n) => f (x + t • v)
  have I : Integrable (Function.uncurry g) ((volume.restrict J).prod volume) := by
    refine (integrable_prod_iff ((hm.comp (show Measurable (fun z : ℝ × E n => z.2 + z.1 • v) by fun_prop)).aestronglyMeasurable)).mpr ⟨?_,?_⟩
    · exact Eventually.of_forall fun t =>
        (measurePreserving_add_right volume (t • v)).integrable_comp_of_integrable hi
    · change Integrable (fun t : ℝ => ∫ x, ‖f (x + t • v)‖) (volume.restrict J)
      simp_rw [integral_add_right_eq_self (fun x => ‖f x‖)]
      exact integrable_const _
  have K : (∫ x, ∫ t in J, g t x) = ∫ x, G (x+v) - G x := by
    apply integral_congr_ae
    filter_upwards [I.prod_left_ae] with x hx
    rw [show J = Ioc (0:ℝ) 1 from rfl, ← intervalIntegral.integral_of_le zero_le_one]
    have D (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1 \ ({s : ℝ | ‖x+s • v‖ = r} ∪
        {s : ℝ | ‖x+s • v‖ = R})) : HasDerivAt (fun s : ℝ => G (x+s • v)) (g t x) t := by
      have h := hd (x+t • v) (fun h => ht.2 (.inl h)) (fun h => ht.2 (.inr h))
      have d := (hasDerivAt_id' t).sub_const t
      have A := (show HasDerivAt (fun s : ℝ => G (x+t • v+s • v)) (g t x) (t-t)
        by rw [sub_self]; exact h).comp (h := fun s : ℝ => s-t) t d
      simpa [Function.comp_def,sub_smul,add_assoc,add_sub_cancel] using! A
    have H := integral_eq_of_hasDerivAt_off_countable_of_le _ _ zero_le_one
      ((crossings x v hv r).union (crossings x v hv R)) (by fun_prop) D
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hx)
    simpa using H
  have it : Integrable (fun x => G (x + v)) := (measurePreserving_add_right volume v).integrable_comp_of_integrable hg
  rw [integral_sub it hg,
    integral_add_right_eq_self,sub_self] at K
  rw [← integral_integral_swap I] at K
  unfold g at K
  simp [integral_add_right_eq_self,J] at K
  exact K


abbrev S (n : ℕ) := sphere (0 : E n) 1
abbrev σ (n : ℕ) := (volume : Measure (E n)).toSphere

lemma polar [NeZero n] (f : E n → ℝ) (hi : Integrable f) :
    (∫ x, f x) = ∫ r in Ioi (0 : ℝ), r^(n-1) *
      ∫ θ : S n, f (r • θ.val) ∂σ n := by
  let μ : Measure (E n) := volume
  let g := fun p : S n × Ioi (0:ℝ) => f (p.2.val • p.1.val)
  have mp := μ.measurePreserving_homeomorphUnitSphereProd
  have eq : g ∘ homeomorphUnitSphereProd (E n) = fun x => f x.val := by
    funext x
    simp [g, homeomorphUnitSphereProd,homeomorphSphereProd,smul_smul,
      norm_ne_zero_iff.mpr (show x.val ≠ 0 from x.property)]
  have I : Integrable g (μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ (E n)-1))) := by
    rw [← mp.integrable_comp_emb (Homeomorph.measurableEmbedding _),eq]
    exact (integrableOn_iff_comap_subtypeVal (measurableSet_singleton (0:E n)).compl).mp hi.integrableOn
  have H := mp.integral_comp (Homeomorph.measurableEmbedding _) g
  simp only [Function.comp_def] at eq
  rw [eq,integral_subtype_comap (measurableSet_singleton _).compl f,restrict_compl_singleton,
    integral_prod_symm g I] at H
  refine H.trans ?_
  simp only [Measure.volumeIoiPow, ENNReal.ofReal,finrank_euclideanSpace_fin]
  rw [integral_withDensity_eq_integral_smul]
  · rw [integral_subtype_comap measurableSet_Ioi (fun r => Real.toNNReal (r^(n-1)) •
        ∫ θ : S n, f (r • θ.val) ∂σ n)]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    simp [NNReal.smul_def,Real.coe_toNNReal _ (pow_nonneg (le_of_lt hr) _)]
  · exact (measurable_subtypeVal.pow_const _).real_toNNReal


variable {R r : ℝ} {v : E n} {f d : E n → ℝ}
def cut (r R : ℝ) (x : E n) := min 1 ((R-‖x‖)/(R-r))
def shell (n : ℕ) (r R : ℝ) := {x : E n | ‖x‖ ∈ Ioo r R}
def flux (v : E n) (f : E n → ℝ) (x : E n) := f x * ⟪x,v⟫ / ‖x‖
def avg (v : E n) (f : E n → ℝ) (s : ℝ) :=
  s^(n-1) * ∫ θ : S n, f (s • θ.val) * ⟪θ.val,v⟫ ∂σ n

lemma annulus [NeZero n] (hr : 0 < r) (h : r < R)
    (hi : IntegrableOn (flux v f) (shell n r R)) :
    (∫ x in shell n r R, flux v f x) = ∫ s in r..R, avg v f s := by
  have hm : MeasurableSet (shell n r R) := measurableSet_Ioo.preimage measurable_norm
  rw [← integral_indicator hm,polar _ ((integrable_indicator_iff hm).mpr hi),
    intervalIntegral.integral_of_le h.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  have sub : Ioo r R ⊆ Ioi 0 := fun _ hx => hr.trans hx.1
  rw [← Set.inter_eq_self_of_subset_right sub, ← setIntegral_indicator measurableSet_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  have pos : 0 < s := hs
  have N (θ : S n) : ‖s • θ.val‖ = s := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos pos, mem_sphere_zero_iff_norm.mp θ.property,mul_one]
  by_cases a : s ∈ Ioo r R
  · rw [indicator_of_mem a]
    dsimp only [avg]
    congr 1
    apply integral_congr_ae
    filter_upwards with θ
    rw [indicator_of_mem (show s • θ.val ∈ shell n r R from by simpa [shell,N] using a)]
    unfold flux
    rw [N,real_inner_smul_left]
    field_simp
  · have b (θ : S n) : s • θ.val ∉ shell n r R := by simpa [shell,N] using a
    rw [indicator_of_notMem a]
    dsimp only
    simp_rw [fun θ => indicator_of_notMem (b θ) (flux v f)]
    simp

lemma cutoffDeriv (hr : 0 < r) (h : r < R) (x : E n) (hx : ‖x‖ < R) (hne : ‖x‖ ≠ r)
    (hd : HasDerivAt (fun t : ℝ => f (x+t • v)) (d x) 0) :
    HasDerivAt (fun t : ℝ => cut r R (x+t • v)*f (x+t • v))
      (cut r R x*d x - (R-r)⁻¹ * (shell n r R).indicator (flux v f) x) 0 := by
  have hc : Continuous (fun t : ℝ => ‖x+t • v‖) := by fun_prop
  have hp := sub_pos.mpr h
  rcases hne.lt_or_gt with a|a
  · rw [indicator_of_notMem (show x ∉ shell n r R from fun z => (not_lt.mpr a.le) z.1)]
    have eq (y : E n) (hy : ‖y‖ < r) : cut r R y = 1 :=
      min_eq_left ((le_div_iff₀ hp).mpr (by linarith))
    rw [eq x a,mul_zero,sub_zero,one_mul]
    apply hd.congr_of_eventuallyEq
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds (show ‖x+(0:ℝ) • v‖ < r by simpa))] with t ht
    rw [eq _ ht,one_mul]
  · have p := hr.trans a
    have A : HasDerivAt (fun t : ℝ => x+t • v) v 0 := by
      simpa only [one_smul] using! (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)
    have D := A.norm_sq.sqrt (by simp [p.ne'])
    simp only [Real.sqrt_sq (norm_nonneg _),zero_smul,add_zero] at D
    have H := (((D.const_sub R).div_const (R-r)).mul hd)
    have eq (y : E n) (hy : r < ‖y‖) : cut r R y = (R-‖y‖)/(R-r) :=
      min_eq_right ((div_le_iff₀ hp).mpr (by linarith))
    rw [indicator_of_mem (show x ∈ shell n r R from ⟨a,hx⟩),eq x a]
    convert H.congr_of_eventuallyEq (f₁ := fun t : ℝ => cut r R (x+t • v)*f (x+t • v)) (by
      filter_upwards [hc.continuousAt.eventually (lt_mem_nhds (show r < ‖x+(0:ℝ) • v‖ by simpa))] with t ht
      simp [eq _ ht]) using 1
    simp [flux]
    field_simp
    ring

lemma layer [NeZero n] (hr : 0 < r) (h : r < R) (hv : ‖v‖ = 1)
    (hf : Continuous f) (hd : Continuous d)
    (D : ∀ x ∈ ball (0:E n) R, HasDerivAt (fun t : ℝ => f (x+t • v)) (d x) 0) :
    (∫ x in ball (0:E n) R, cut r R x*d x) = (R-r)⁻¹ * ∫ s in r..R, avg v f s := by
  let B := ball (0:E n) R
  let G := fun x => cut r R x * f x
  let L := fun x => cut r R x * d x
  have C : Continuous (cut r R : E n → ℝ) := by unfold cut; fun_prop
  have cg : Continuous (B.indicator G) := by
    apply continuous_indicator _ (C.mul hf).continuousOn
    intro x hx
    rw [show B = ball (0:E n) R from rfl,frontier_ball _ (hr.trans h).ne'] at hx
    simp [cut,mem_sphere_zero_iff_norm.mp hx]
  have ig : Integrable (B.indicator G) := (integrable_indicator_iff measurableSet_ball).mpr
    (((C.mul hf).continuousOn.integrableOn_compact (isCompact_closedBall (0:E n) R)).mono_set
      ball_subset_closedBall)
  have il : Integrable (B.indicator L) := (integrable_indicator_iff measurableSet_ball).mpr
    (((C.mul hd).continuousOn.integrableOn_compact (isCompact_closedBall (0:E n) R)).mono_set
      ball_subset_closedBall)
  have hm : MeasurableSet (shell n r R) := measurableSet_Ioo.preimage measurable_norm
  have fi : IntegrableOn (flux v f) (shell n r R) := by
    have hc : ContinuousOn (flux v f) (closedBall 0 R \ ball 0 r) := by
      apply (hf.mul (continuous_id.inner continuous_const)).continuousOn.div continuous_norm.continuousOn
      intro x hx
      exact (hr.trans_le (le_of_not_gt (fun z => hx.2 (mem_ball_zero_iff.mpr z)))).ne'
    exact (hc.integrableOn_compact ((isCompact_closedBall _ _).diff isOpen_ball)).mono_set
      fun x hx => ⟨mem_closedBall_zero_iff.mpr hx.2.le,fun z => hx.1.not_ge (mem_ball_zero_iff.mp z).le⟩
  have ii := ((integrable_indicator_iff hm).mpr fi).const_mul (R-r)⁻¹
  have H := slice v hv r R (B.indicator G)
    (fun x => B.indicator L x - (R-r)⁻¹ * (shell n r R).indicator (flux v f) x)
    cg ig (by have mb : MeasurableSet B := measurableSet_ball; unfold L flux cut; fun_prop) (il.sub ii) (by
      intro x a b
      have c : Continuous (fun t : ℝ => ‖x+t • v‖) := by fun_prop
      rcases b.lt_or_gt with z|z
      · have hx := mem_ball_zero_iff.mpr z
        rw [indicator_of_mem hx]
        apply (cutoffDeriv hr h x z a (D x hx)).congr_of_eventuallyEq
        filter_upwards [c.continuousAt.eventually (gt_mem_nhds (show ‖x+(0:ℝ) • v‖ < R by simpa))] with t ht
        exact indicator_of_mem (mem_ball_zero_iff.mpr ht) G
      · rw [indicator_of_notMem (show x ∉ B from fun m => z.not_ge (mem_ball_zero_iff.mp m).le),
          indicator_of_notMem (show x ∉ shell n r R from fun m => z.not_ge m.2.le),mul_zero,sub_zero]
        apply (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
        filter_upwards [c.continuousAt.eventually (lt_mem_nhds (show R < ‖x+(0:ℝ) • v‖ by simpa))] with t ht
        exact indicator_of_notMem (show x+t • v ∉ B from fun m =>
          (not_lt.mpr (le_of_lt ht)) (mem_ball_zero_iff.mp m)) G)
  rw [integral_sub il ii,integral_indicator measurableSet_ball,integral_const_mul,
    integral_indicator hm,annulus hr h fi] at H
  exact sub_eq_zero.mp H

lemma directional [NeZero n] (hR : 0 < R) (hv : ‖v‖ = 1)
    (hf : Continuous f) (hd : Continuous d)
    (D : ∀ x ∈ ball (0:E n) R, HasDerivAt (fun t : ℝ => f (x+t • v)) (d x) 0) :
    (∫ x in ball (0:E n) R, d x) = avg v f R := by
  have C : Continuous (avg v f) := by
    have H := continuous_parametric_integral_of_continuous (μ := σ n)
      (f := fun s : ℝ => fun θ : S n => f (s • θ.val) * ⟪θ.val,v⟫)
      (by unfold Function.uncurry; fun_prop) isCompact_univ
    rw [Measure.restrict_univ] at H
    exact (continuous_id.pow _).mul H
  have A := (intervalIntegral.integral_hasDerivAt_left
    (C.intervalIntegrable R R) C.stronglyMeasurable.stronglyMeasurableAtFilter
    C.continuousAt).tendsto_slope.mono_left (nhdsLT_le_nhdsNE R)
  have L : Tendsto (fun r => ∫ x in ball (0:E n) R, cut r R x*d x)
      (𝓝[<] R) (𝓝 (∫ x in ball (0:E n) R, d x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖d x‖)
      (Eventually.of_forall fun r => (show Continuous (fun x => cut r R x*d x) by
        unfold cut; fun_prop).aestronglyMeasurable) ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with r hr
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      have hp := sub_pos.mpr (mem_ball_zero_iff.mp hx)
      have hz : 0 < R-r := sub_pos.mpr hr
      rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ cut r R x from
        le_min zero_le_one (div_nonneg hp.le hz.le))]
      exact mul_le_of_le_one_left (norm_nonneg _) (min_le_left _ _)
    · exact (hd.norm.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
        ball_subset_closedBall
    · filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (lt_mem_nhds (mem_ball_zero_iff.mp hx))] with r hr h
      rw [cut,min_eq_left ((le_div_iff₀ (sub_pos.mpr (show r < R from hr))).mpr
        (by change ‖x‖ < r at h; linarith)),one_mul]
  apply tendsto_nhds_unique L
  have T := A.neg
  rw [neg_neg] at T
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hR)] with r hr hp
  rw [layer hp hr hv hf hd D]
  simp [slope_def_field,div_eq_mul_inv,mul_comm]
  rw [← neg_mul,← inv_neg,neg_sub]

lemma localDir [NeZero n] (hR : 0 < R) (hv : ‖v‖ = 1)
    (hf : ContinuousOn f (closedBall 0 R)) (hd : ContinuousOn d (closedBall 0 R))
    (D : ∀ x ∈ ball (0:E n) R, HasDerivAt (fun t : ℝ => f (x+t • v)) (d x) 0) :
    (∫ x in ball (0:E n) R, d x) = avg v f R := by
  have ext (g : E n → ℝ) (hg : ContinuousOn g (closedBall 0 R)) :
      ∃ G : E n → ℝ, Continuous G ∧ EqOn G g (closedBall 0 R) := by
    obtain ⟨G,hG⟩ := ContinuousMap.exists_extension' isClosed_closedBall.isClosedEmbedding_subtypeVal
      (⟨_,continuousOn_iff_continuous_domRestrict.mp hg⟩ : C(↥(closedBall (0:E n) R),ℝ))
    exact ⟨G,G.continuous,fun x hx => congrFun hG ⟨x,hx⟩⟩
  obtain ⟨F,cF,eF⟩ := ext f hf
  obtain ⟨G,cG,eG⟩ := ext d hd
  rw [← setIntegral_congr_fun measurableSet_ball (eG.mono ball_subset_closedBall),
    directional hR hv cF cG]
  · unfold avg
    congr 1
    apply integral_congr_ae
    filter_upwards with θ
    rw [eF (show R • θ.val ∈ closedBall (0:E n) R by
      rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos hR,
        mem_sphere_zero_iff_norm.mp θ.property,mul_one])]
  · intro x hx
    rw [eG (ball_subset_closedBall hx)]
    apply (D x hx).congr_of_eventuallyEq
    have H : Continuous (fun t : ℝ => x+t • v) := by fun_prop
    filter_upwards [H.continuousAt.eventually (isOpen_ball.eventually_mem
      (show x+(0:ℝ) • v ∈ ball 0 R by simpa using hx))] with t ht
    exact eF (ball_subset_closedBall ht)


abbrev b (n : ℕ) := EuclideanSpace.basisFun (Fin n) ℝ
def divergence (F : E n → E n) (x : E n) := ∑ i, ⟪fderiv ℝ F x (b n i), b n i⟫

set_option maxHeartbeats 600000 in
/-- ana.forms.divergence.proof. Cut off in a thin annulus and take the radial limit. -/
theorem ballFlux [NeZero n] (a : E n) (hR : 0 < R) (F : E n → E n)
    (hf : ∀ x ∈ closedBall a R, ContDiffAt ℝ 1 F x) :
    (∫ x in ball a R, divergence F x) =
    R^(n-1) * ∫ θ : S n, ⟪F (a + R • θ.val), θ.val⟫ ∂σ n := by
  have inside (x : E n) (hx : x ∈ closedBall 0 R) : a+x ∈ closedBall a R := by
    simpa [mem_closedBall,dist_eq_norm] using hx
  let g := fun (i : Fin n) (x : E n) => ⟪F (a+x),b n i⟫
  let p := fun (i : Fin n) (x : E n) => ⟪fderiv ℝ F (a+x) (b n i),b n i⟫
  have C : ContinuousOn (fun x => F (a+x)) (closedBall 0 R) := fun x hx =>
    ((hf _ (inside _ hx)).continuousAt.comp (f := fun y => a+y)
      (by fun_prop)).continuousWithinAt
  have P (i : Fin n) : ContinuousOn (p i) (closedBall 0 R) := by
    intro x hx
    have H := (hf _ (inside _ hx)).fderiv_right (m := 0) (by simp)
    exact (((H.continuousAt.comp (f := fun y => a+y) (by fun_prop)).clm_apply
      continuousAt_const).inner continuousAt_const).continuousWithinAt
  have L (i : Fin n) : (∫ x in ball (0:E n) R, p i x) = avg (b n i) (g i) R := by
    apply localDir hR ((b n).norm_eq_one i) (C.inner continuousOn_const) (P i)
    intro x hx
    have D : HasDerivAt (fun t : ℝ => a+(x+t • b n i)) (b n i) 0 := by
      simpa only [one_smul] using! ((((hasDerivAt_id' (0:ℝ)).smul_const (b n i)).const_add x).const_add a)
    have H := hf _ (inside _ (ball_subset_closedBall hx))
    have Z := (H.differentiableAt (by simp)).hasFDerivAt
    have A : HasFDerivAt F (fderiv ℝ F (a+x)) (a+(x+(0:ℝ) • b n i)) := by simpa using Z
    simpa [g,p,Function.comp_def] using! (A.comp_hasDerivAt 0 D).inner ℝ
      (hasDerivAt_const (0:ℝ) (b n i))
  have eq : (fun x => a+x) ⁻¹' ball a R = ball (0:E n) R := by
    ext x; simp [mem_ball,dist_eq_norm]
  rw [← (measurePreserving_add_left volume a).setIntegral_preimage_emb
    (Homeomorph.addLeft a).measurableEmbedding,eq]
  change (∫ x in ball (0:E n) R, ∑ i, p i x) = _
  rw [integral_finsetSum _ (fun i _ =>
    ((P i).integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall)]
  simp_rw [L,avg]
  rw [← Finset.mul_sum, ← integral_finsetSum]
  · congr 1
    apply integral_congr_ae
    filter_upwards with θ
    unfold g
    simp_rw [fun i => real_inner_comm (b n i) θ.val]
    exact (b n).sum_inner_mul_inner _ _
  · intro i _
    have ct : Continuous (fun θ : S n => F (a+R • θ.val)) := by
      rw [← continuousOn_univ]
      apply C.comp (f := fun θ : S n => R • θ.val) (by fun_prop)
      intro θ _
      rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos hR,
        mem_sphere_zero_iff_norm.mp θ.property,mul_one]
    exact ((ct.inner continuous_const).mul (continuous_subtypeVal.inner
      continuous_const)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end Arche.Lessons.Forms.Divergence
