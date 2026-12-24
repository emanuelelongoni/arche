import Mathlib

open MeasureTheory Metric Set Filter
open scoped Topology RealInnerProductSpace
noncomputable section
namespace Arche.Lessons.Pde.MeanValue
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
variable {n : ℕ}
abbrev B (n : ℕ) := ball (0 : E n) 1
abbrev e (i : Fin n) : E n := EuclideanSpace.single i 1
def D (u : E n → ℝ) (i : Fin n) (x : E n) := fderiv ℝ u x (e i)
def harmonic (u : E n → ℝ) := ContDiff ℝ 2 u ∧ ∀ x, ∑ i, D (D u i) i x = 0

lemma intB {F : Type} [NormedAddCommGroup F] {f : E n → F} (h : Continuous f) :
    IntegrableOn f (B n) := (h.continuousOn.integrableOn_compact
      (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall

def w (x : E n) := (1/2 : ℝ) * (1 - (min ‖x‖ 1)^2)

lemma ibp [Nonempty (Fin n)] (f : E n → ℝ) (hf : ContDiff ℝ 1 f) (i : Fin n) :
    (∫ y in B n, y i * f y) = ∫ y in B n, D f i y * w y := by
  obtain ⟨_,hl⟩ := hf.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0 : E n) 1) (isCompact_closedBall _ _)
  obtain ⟨g,lg,eg⟩ := hl.extend_real
  have cp : ContDiff ℝ 1 (fun t : ℝ => (1/2 : ℝ) * (1-t^2)) := by fun_prop
  obtain ⟨K,hK⟩ := cp.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_Icc 0 1) isCompact_Icc
  have lw : LipschitzWith K (w (n := n)) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have m (x : E n) : min ‖x‖ 1 ∈ Icc (0:ℝ) 1 :=
      ⟨le_min (norm_nonneg _) zero_le_one,min_le_right _ _⟩
    refine (hK.dist_le_mul _ (m x) _ (m y)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    simpa using (lipschitzWith_one_norm.min_const 1).dist_le_mul x y
  have off (x : E n) (hx : 1 ≤ ‖x‖) : w x = 0 := by simp [w,min_eq_right hx]
  have hw : HasCompactSupport (w (n := n)) := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1)
    intro x h
    simp only [mem_closedBall,dist_zero_right]
    exact le_of_not_gt fun a => h (off x a.le)
  have bd : ∀ᵐ x : E n, ‖x‖ ≠ 1 := by
    rw [ae_iff]
    simpa [sphere] using Measure.addHaar_sphere (volume : Measure (E n)) 0 1
  rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
  trans ∫ y, lineDeriv ℝ w y (-(e i)) * g y
  · apply integral_congr_ae
    filter_upwards [bd] with y hy
    rcases lt_or_gt_of_ne hy with h|h
    · have a : y ∈ B n := by simpa [B] using h
      rw [indicator_of_mem a, ← eg (ball_subset_closedBall a)]
      have d := ((((hasFDerivAt_id (𝕜 := ℝ) y).norm_sq.const_sub 1).const_smul
        (1/2 : ℝ)).hasLineDerivAt (-(e i)))
      have eq : w =ᶠ[𝓝 y] (1/2 : ℝ) • (fun z : E n => 1 - ‖id z‖ ^ 2) := by
        filter_upwards [isOpen_ball.mem_nhds a] with z hz
        simp [w,min_eq_left (show ‖z‖ ≤ 1 by simpa using (mem_ball.mp hz).le)]
      rw [(d.congr_of_eventuallyEq eq).lineDeriv]
      simp [e,innerSL_apply_apply,EuclideanSpace.inner_single_right]

    · rw [indicator_of_notMem (show y ∉ B n by simp [B,h.not_gt])]
      have eq : w =ᶠ[𝓝 y] (fun _ : E n => (0:ℝ)) := by
        filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds h)] with z hz
        exact off z (le_of_lt hz)
      rw [(((hasFDerivAt_const (𝕜 := ℝ) (0:ℝ) y).hasLineDerivAt
        (-(e i))).congr_of_eventuallyEq eq).lineDeriv]
      simp
  rw [← lg.integral_lineDeriv_mul_eq lw hw]
  apply integral_congr_ae
  filter_upwards with y
  by_cases a : y ∈ B n
  · rw [indicator_of_mem a]
    have eq : g =ᶠ[𝓝 y] f := by
      filter_upwards [isOpen_ball.mem_nhds a] with z hz
      exact (eg (ball_subset_closedBall hz)).symm
    rw [((((hf.differentiable one_ne_zero) y).hasFDerivAt.hasLineDerivAt
      (e i)).congr_of_eventuallyEq eq).lineDeriv]
    rfl
  rw [indicator_of_notMem a,off y (by simpa [B] using a),mul_zero]

variable {u : E n → ℝ}
lemma radius (hu : ContDiff ℝ 2 u) (x : E n) (r : ℝ) :
    HasDerivAt (fun t : ℝ => ∫ y in B n, u (x + t • y))
      (∫ y in B n, fderiv ℝ u (x + r • y) y) r := by
  let F := fun (t : ℝ) (y : E n) => u (x + t • y)
  have du := hu.differentiable (by decide)
  have cu := hu.continuous_fderiv (by decide)
  have df (t : ℝ) (y : E n) : HasDerivAt (fun s => F s y)
      (fderiv ℝ u (x + t • y) y) t := by
    have dt : HasDerivAt (fun s : ℝ => x + s • y) y t := by
      simpa using (((hasDerivAt_id' t).smul_const y).const_add x)
    exact (du _).hasFDerivAt.comp_hasDerivAt t dt
  have cf : Continuous (fun p : ℝ × E n => fderiv ℝ (fun s => F s p.2) p.1) := by
    simp_rw [fun p : ℝ × E n => (df p.1 p.2).hasFDerivAt.fderiv]
    change Continuous (fun p : ℝ × E n => (1 : ℝ →L[ℝ] ℝ).smulRight (fderiv ℝ u (x + p.1 • p.2) p.2))
    fun_prop
  have h := hasFDerivAt_integral_of_continuousOn_fderiv (μ := volume) (𝕜 := ℝ)
    (F := F) (univ_mem : univ ∈ 𝓝 r) (isCompact_closedBall (0 : E n) 1)
    measurableSet_ball (measure_ball_lt_top.ne) ball_subset_closedBall
    (by unfold Function.uncurry F; have := hu.continuous; fun_prop)
    (fun y _ t _ => (df t y).differentiableAt.differentiableWithinAt) cf.continuousOn
  have a := h.hasDerivAt
  have cc := cf.comp (continuous_const.prodMk continuous_id : Continuous (fun y : E n => (r,y)))
  change Continuous (fun y : E n => fderiv ℝ (fun s => F s y) r) at cc
  erw [ContinuousLinearMap.integral_apply (intB cc) 1] at a
  simpa only [fun y => (df r y).hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply,one_smul] using a

lemma expandD (L : E n →L[ℝ] ℝ) (y : E n) :
    L y = ∑ i, y i * L (e i) := by
  simpa [e] using (congrArg L ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr y)).symm

lemma smoothD (h : ContDiff ℝ 2 u) (i : Fin n) : ContDiff ℝ 1 (D u i) :=
  (h.fderiv_right (m := 1) (by decide)).clm_apply contDiff_const

/-- ana.pde.mean-value.proof, step 1 on all of Euclidean space, before normalizing. -/
theorem weighted [Nonempty (Fin n)] (hu : ContDiff ℝ 2 u) (x : E n) (r : ℝ) :
    HasDerivAt (fun t : ℝ => ∫ y in B n, u (x + t • y))
      (∫ y in B n, (r * ∑ i, D (D u i) i (x + r • y)) * w y) r := by
  let f := fun (i : Fin n) (y : E n) => D u i (x + r • y)
  have c (i) : ContDiff ℝ 1 (f i) := (smoothD hu i).comp (by fun_prop :
    ContDiff ℝ 1 (fun y : E n => x + r • y))
  have chain (i) (y : E n) : D (f i) i y = r * D (D u i) i (x + r • y) := by
    have d := (((smoothD hu i).differentiable one_ne_zero) (x + r • y)).hasFDerivAt.comp y
      (((hasFDerivAt_id (𝕜 := ℝ) y).const_smul r).const_add x)
    change fderiv ℝ (D u i ∘ (fun z : E n => x + r • z)) y (e i) = _
    erw [d.fderiv]
    simp [D]
  have h := radius hu x r
  have eq : (∫ y in B n, fderiv ℝ u (x + r • y) y) =
      ∫ y in B n, (r * ∑ i, D (D u i) i (x + r • y)) * w y := by
    simp_rw [show ∀ y : E n, fderiv ℝ u (x + r • y) y = ∑ i, y i * D u i (x + r • y) from fun y => expandD _ y, Finset.mul_sum, Finset.sum_mul]
    have a (i) : IntegrableOn (fun y : E n => y i * f i y) (B n) := by
      apply intB
      have := (c i).continuous
      fun_prop
    have b (i) : IntegrableOn (fun y : E n => D (f i) i y * w y) (B n) := by
      apply intB
      have := (c i).continuous_fderiv one_ne_zero
      unfold D w
      fun_prop
    simp_rw [← chain]
    rw [integral_finsetSum _ (fun i _ => a i),integral_finsetSum _ (fun i _ => b i)]
    exact Finset.sum_congr rfl fun i _ => ibp _ (c i) i
  rwa [← eq]

/-- ana.pde.mean-value.proof, step 2, ball identity for entire harmonic functions. -/
theorem ballMean [Nonempty (Fin n)] (hu : harmonic u) (x : E n) {r : ℝ} (hr : 0 < r) :
    (∫ z in ball x r, u z) = r^n * (volume.real (B n) * u x) := by
  let M := fun t : ℝ => ∫ y in B n, u (x + t • y)
  have zero (t) : HasDerivAt M 0 t := by simpa [hu.2,M] using weighted hu.1 x t
  have eq := is_const_of_deriv_eq_zero (fun t => (zero t).differentiableAt)
    (fun t => (zero t).deriv) r 0
  have m : M r = volume.real (B n) * u x := by
    rw [eq]
    simp [M]
  let g := (ball x r).indicator u
  have scale := volume.integral_comp_smul_of_nonneg (fun z => g (x+z)) r (hR := hr.le)
  rw [integral_add_left_eq_self,finrank_euclideanSpace_fin,smul_eq_mul] at scale
  have sub : M r = ∫ y, g (x+r • y) := by
    unfold M
    rw [← integral_indicator measurableSet_ball]
    apply integral_congr_ae
    filter_upwards with y
    have test : x+r • y ∈ ball x r ↔ y ∈ B n := by
      simp [B,dist_eq_norm,norm_smul,abs_of_pos hr]
      simpa using (show r * ‖y‖ < r * 1 ↔ ‖y‖ < 1 from mul_lt_mul_iff_right₀ hr)
    by_cases h : y ∈ B n
    · exact (indicator_of_mem h _).trans (indicator_of_mem (test.mpr h) u).symm
    exact (indicator_of_notMem h _).trans (indicator_of_notMem (mt test.mp h) u).symm
  rw [← m,sub,scale,mul_inv_cancel_left₀ (pow_ne_zero n hr.ne')]
  exact (integral_indicator measurableSet_ball).symm

lemma shift (hu : harmonic u) (c : ℝ) : harmonic (fun z => u z - c) := by
  refine ⟨hu.1.sub contDiff_const,fun x => ?_⟩
  have eq : ∀ i, D (fun z => u z - c) i = D u i := by
    intro i
    funext y
    unfold D
    rw [(((hu.1.differentiable (by decide)) y).hasFDerivAt.sub_const c).fderiv]
  simp_rw [eq]
  exact hu.2 x

variable {U : Set (E n)}
def Harm (U : Set (E n)) (u : E n → ℝ) :=
  ∀ x ∈ U, ContDiffAt ℝ 2 u x ∧ ∑ i, D (D u i) i x = 0

lemma localize (op : IsOpen U) (hu : Harm U u) {x : E n} {r : ℝ} (hr : 0 < r) (subr : closedBall x r ⊆ U) :
    ∃ R : ℝ, r < R ∧ ball x R ⊆ U ∧ ∃ f : E n → ℝ, ContDiff ℝ 2 f ∧
    EqOn f u (ball x R) ∧ ∀ z ∈ ball x R, ∑ i, D (D f i) i z = 0 := by
  obtain ⟨δ,hδ,sub⟩ := (isCompact_closedBall _ _).exists_cthickening_subset_open op subr
  rw [cthickening_closedBall hδ.le hr.le] at sub
  let R := δ+r
  let b : ContDiffBump x := ⟨δ/2+r,R,by positivity,by unfold R; linarith⟩
  let f := fun z => b z * u z
  have sm : ContDiff ℝ 2 f := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases h : z ∈ U
    · exact b.contDiffAt.mul (hu z h).1
    have d : R < dist z x := lt_of_not_ge fun a => h (sub (mem_closedBall.mpr a))
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [(continuous_id.dist (continuous_const (y := x))).continuousAt.eventually
      (lt_mem_nhds d)] with y hy
    exact mul_eq_zero_of_left (b.zero_of_le_dist (le_of_lt hy)) _
  have incl : ball x b.rIn ⊆ U := (ball_subset_closedBall.trans
    (closedBall_subset_closedBall b.rIn_lt_rOut.le)).trans sub
  have eq : EqOn f u (ball x b.rIn) :=
    fun z hz => by simp [f,b.one_of_mem_closedBall (ball_subset_closedBall hz)]
  refine ⟨b.rIn,show r < δ/2+r by linarith,incl,f,sm,eq,fun z hz => ?_⟩
  have ev : f =ᶠ[𝓝 z] u := Eventually.mono (isOpen_ball.mem_nhds hz) fun _ h => eq h
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (hu z (incl hz)).2
  have a : D f i =ᶠ[𝓝 z] D u i := (ev.fderiv (𝕜 := ℝ)).mono fun _ h => congrArg (· (e i)) h
  exact congrArg (· (e i)) (a.fderiv_eq (𝕜 := ℝ))

variable [Nonempty (Fin n)]
abbrev S (n : ℕ) := sphere (0 : E n) 1
abbrev σ (n : ℕ) := (volume : Measure (E n)).toSphere
def surface (f : E n → ℝ) (t : ℝ) := ∫ θ : S n, f (t • θ.val) ∂σ n

lemma polar (f : E n → ℝ) (cf : Continuous f) {r : ℝ} (hr : 0 < r) :
    (∫ y in ball 0 r, f y) = ∫ t in (0:ℝ)..r, t^(n-1) * surface f t := by
  let g := (ball 0 r).indicator f
  let H := homeomorphUnitSphereProd (E n)
  let F := fun p => g (H.symm p).val
  have mp := (volume : Measure (E n)).measurePreserving_homeomorphUnitSphereProd
  have eq : F ∘ H = fun y => g y.val := by ext y; simp [F]
  have hi : Integrable g := (integrable_indicator_iff measurableSet_ball).mpr
    ((cf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall)
  have int : Integrable F ((σ n).prod (Measure.volumeIoiPow (Module.finrank ℝ (E n)-1))) := by
    apply (mp.integrable_comp_emb H.measurableEmbedding).mp
    rw [eq]
    exact (integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).mp hi.integrableOn
  have a := mp.integral_comp H.measurableEmbedding F
  change (∫ y, (F ∘ H) y ∂volume.comap Subtype.val) = _ at a
  rw [eq,integral_subtype_comap (measurableSet_singleton _).compl g,
    restrict_compl_singleton,integral_prod_symm _ int] at a
  rw [← integral_indicator measurableSet_ball]
  refine a.trans ?_
  have fiber (s : Ioi (0:ℝ)) : (∫ θ : S n, F (θ,s) ∂σ n) =
      (Iio r).indicator (surface f) s.val := by
    have e (θ : S n) : F (θ,s) = if s.val < r then f (s.val • θ.val) else 0 := by
      change g (s.val • θ.val) = _
      have h : ‖θ.val‖ = 1 := by simp [S]
      simp [g,indicator,norm_smul,h,abs_of_pos (show 0 < s.val from s.property)]
    simp_rw [e]
    by_cases h : s.val < r <;> simp [indicator,h,surface]
  change (∫ s : Ioi (0:ℝ), (∫ θ : S n, F (θ,s) ∂σ n)
    ∂Measure.volumeIoiPow (Module.finrank ℝ (E n)-1)) = _
  simp_rw [fiber,finrank_euclideanSpace_fin]
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul,
    integral_subtype_comap measurableSet_Ioi (fun t => Real.toNNReal (t^(n-1)) •
      (Iio r).indicator (surface f) t), intervalIntegral.integral_of_le hr.le,
    ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  · have eq' : (Ioo 0 r) = Ioi 0 ∩ Iio r := rfl
    rw [eq',← setIntegral_indicator measurableSet_Iio]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    dsimp only
    rw [NNReal.smul_def,Real.coe_toNNReal _ (pow_nonneg (le_of_lt ht) _)]
    by_cases h : t < r <;> simp [indicator,h]
  · exact (measurable_subtypeVal.pow_const _).real_toNNReal

omit [Nonempty (Fin n)] in
lemma fixedScale (f : E n → ℝ) (x : E n) {r : ℝ} (hr : 0 < r) :
    (∫ y in ball x r, f y) = r^n * ∫ y in B n, f (x+r • y) := by
  let g := (ball x r).indicator f
  have scale := volume.integral_comp_smul_of_nonneg (fun z => g (x+z)) r (hR := hr.le)
  rw [integral_add_left_eq_self,finrank_euclideanSpace_fin,smul_eq_mul] at scale
  have sub : (∫ y in B n, f (x+r • y)) = ∫ y, g (x+r • y) := by
    rw [← integral_indicator measurableSet_ball]
    apply integral_congr_ae
    filter_upwards with y
    have test : x+r • y ∈ ball x r ↔ y ∈ B n := by
      simp [B,dist_eq_norm,norm_smul,abs_of_pos hr]
      simpa using (show r * ‖y‖ < r * 1 ↔ ‖y‖ < 1 from mul_lt_mul_iff_right₀ hr)
    by_cases h : y ∈ B n
    · exact (indicator_of_mem h _).trans (indicator_of_mem (test.mpr h) f).symm
    exact (indicator_of_notMem h _).trans (indicator_of_notMem (mt test.mp h) f).symm
  rw [sub,scale,mul_inv_cancel_left₀ (pow_ne_zero n hr.ne')]
  exact (integral_indicator measurableSet_ball).symm


lemma fixedMean (f : E n → ℝ) (cf : ContDiff ℝ 2 f) (x : E n) {R : ℝ}
    (harm : ∀ z ∈ ball x R, ∑ i, D (D f i) i z = 0) {t : ℝ} (pt : 0 < t) (st : t < R) :
    (∫ y in B n, f (x+t • y)) = volume.real (B n) * f x := by
  let M := fun t : ℝ => ∫ y in B n, f (x+t • y)
  have inside {t : ℝ} (ht : t ∈ ball 0 R) {y : E n} (hy : y ∈ B n) :
      x+t • y ∈ ball x R := by
    have a : ‖t‖ < R := by simpa using ht
    have b : ‖y‖ < 1 := by simpa [B] using hy
    simpa [dist_eq_norm,norm_smul] using (mul_le_of_le_one_right (norm_nonneg t) b.le).trans_lt a
  have dz (t : ℝ) (ht : t ∈ ball 0 R) : HasDerivAt M 0 t := by
    have h := weighted cf x t
    have z : (∫ y in B n, (t * ∑ i, D (D f i) i (x+t • y)) * w y) = 0 := by
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro y hy
      simp [harm _ (inside ht hy)]
    rwa [z] at h
  have hr := pt.trans st
  have ht : t ∈ ball (0:ℝ) R := by simpa [abs_of_pos pt]
  have a : M t = M 0 := isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball (0:ℝ) R).isPreconnected (fun s hs => (dz s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (dz s hs).deriv) ht (mem_ball_self hr)

  simpa [M] using a

omit [Nonempty (Fin n)] in
lemma surfaceContinuous (f : E n → ℝ) (cf : Continuous f) : Continuous (surface f) := by
  unfold surface
  simpa only [Measure.restrict_univ] using
    (continuous_parametric_integral_of_continuous (μ := σ n)
      (f := fun t : ℝ => fun y : S n => f (t • y.val))
      (by unfold Function.uncurry; fun_prop) isCompact_univ)

lemma polarDerivative (f : E n → ℝ) (cf : Continuous f) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t => ∫ y in ball 0 t, f y) (r^(n-1) * surface f r) r := by
  have c := (continuous_id.pow (n-1)).mul (surfaceContinuous f cf)
  exact (intervalIntegral.integral_hasDerivAt_right (a := 0)
    (c.intervalIntegrable _ _) c.stronglyMeasurable.stronglyMeasurableAtFilter
    c.continuousAt).congr_of_eventuallyEq
      (Eventually.mono (Ioi_mem_nhds hr) fun _ h => polar f cf h)

/-- ana.pde.mean-value.proof, part (a). The ball integral and the surface
integral have their unnormalized values on every interior closed ball. -/
theorem means (op : IsOpen U) (hu : Harm U u) {x : E n} {r : ℝ} (hr : 0 < r)
    (sub : closedBall x r ⊆ U) :
    (∫ y in ball x r, u y) = r^n * (volume.real (B n) * u x) ∧
    surface (fun y => u (x+y)) r = (n:ℝ) * volume.real (B n) * u x := by
  obtain ⟨R,hR,_,f,cf,eq,hf⟩ := localize op hu hr sub
  have fx := eq (mem_ball_self (hr.trans hR))
  constructor
  · rw [← fx,← fixedMean f cf x hf hr hR,← fixedScale f x hr]
    exact setIntegral_congr_fun measurableSet_ball fun y hy => (eq (ball_subset_ball hR.le hy)).symm
  let g := fun y => f (x+y)
  have dp := polarDerivative g (by have := cf.continuous; unfold g; fun_prop) hr
  have dc := polarDerivative (fun _ : E n => f x) continuous_const hr
  have a : (fun t => ∫ y in ball (0:E n) t, g y) =ᶠ[𝓝 r]
      fun t => ∫ _y in ball (0:E n) t, f x := by
    filter_upwards [Ioo_mem_nhds hr hR] with t ht
    rw [fixedScale g 0 ht.1,fixedScale _ 0 ht.1]
    simp only [g,zero_add,fixedMean f cf x hf ht.1 ht.2,setIntegral_const,smul_eq_mul]
  have val := mul_left_cancel₀ (pow_ne_zero (n-1) hr.ne') ((dp.congr_of_eventuallyEq a.symm).unique dc)
  trans surface g r
  · apply integral_congr_ae
    filter_upwards with θ
    exact (eq (show x+r • θ.val ∈ ball x R by
      simpa [dist_eq_norm,norm_smul,abs_of_pos hr] using hR)).symm
  rw [val]
  simp [surface,σ,Measure.toSphere_real_apply_univ,B,fx]

def MV (U : Set (E n)) (u : E n → ℝ) :=
  ∀ x : E n, ∀ t : ℝ, 0 < t → closedBall x t ⊆ U →
    (∫ y in ball x t, u y) = t^n * (volume.real (B n) * u x)

def bump (R : ℝ) (z : E n) := expNegInvGlue (1 - ‖R⁻¹ • z‖^2)
omit [Nonempty (Fin n)] in
lemma bumpSmooth (R : ℝ) : ContDiff ℝ (↑(⊤ : ℕ∞)) (bump (n := n) R) :=
  (expNegInvGlue.contDiff (n := ⊤)).comp (contDiff_const.sub
    ((contDiff_id.const_smul R⁻¹).norm_sq ℝ))

omit [Nonempty (Fin n)] in
lemma bumpOff {R : ℝ} (p : 0 < R) (z : E n) (h : z ∉ ball 0 R) : bump R z = 0 := by
  have a : 1 ≤ ‖R⁻¹ • z‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos p,inv_mul_eq_div,le_div_iff₀ p]
    simpa using h
  exact expNegInvGlue.zero_of_nonpos (by nlinarith)

lemma smoothMean {f : E n → ℝ} (cf : Continuous f) {x : E n} {R : ℝ} (p : 0 < R)
    (m : ∀ t : ℝ, 0 < t → t < R → (∫ z in ball x t, f z) =
      t^n * (volume.real (B n) * f x)) :
    convolution f (bump R) (ContinuousLinearMap.mul ℝ ℝ) volume x =
      f x * ∫ z : E n, bump R z := by
  let g := fun y => f (x+y)
  have cg : Continuous g := by unfold g; fun_prop
  have sphereEq (t : ℝ) (pt : 0 < t) (ht : t < R) :
      surface g t = surface (fun _ : E n => f x) t := by
    have a : (fun s => ∫ y in ball (0:E n) s, g y) =ᶠ[𝓝 t]
        fun s => ∫ _y in ball (0:E n) s, f x := by
      filter_upwards [Ioo_mem_nhds pt ht] with s hs
      have l := m s hs.1 hs.2
      rw [fixedScale f x hs.1] at l
      rw [fixedScale g 0 hs.1,fixedScale _ 0 hs.1]
      simpa only [g,zero_add,setIntegral_const,smul_eq_mul] using l
    exact mul_left_cancel₀ (pow_ne_zero (n-1) pt.ne')
      (((polarDerivative g cg pt).congr_of_eventuallyEq a.symm).unique
        (polarDerivative _ continuous_const pt))
  rw [convolution_def,← integral_add_left_eq_self _ x,← integral_const_mul]
  have e : (fun y => (ContinuousLinearMap.mul ℝ ℝ) (f (x+y)) (bump R (x-(x+y)))) =
      fun y => g y * bump R y := by
    ext y
    simp [bump,g]
  rw [e]
  have cb := (bumpSmooth (n := n) R).continuous
  have rad (k : E n → ℝ) (ck : Continuous k) :
      (∫ y, k y * bump R y) = ∫ t in (0:ℝ)..R,
        t^(n-1) * (surface k t * expNegInvGlue (1 - (|R⁻¹| * |t|)^2)) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball 0 R)
      (fun z hz => by rw [bumpOff p z hz,mul_zero]),polar (fun y => k y * bump R y) (ck.mul cb) p]
    unfold surface
    simp [bump,norm_smul,integral_mul_const]
  rw [rad g cg,rad (fun _ => f x) continuous_const]
  rw [intervalIntegral.integral_of_le p.le,intervalIntegral.integral_of_le p.le,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact setIntegral_congr_fun measurableSet_Ioo fun t ht => by simp [sphereEq t ht.1 ht.2]

lemma smoothed (op : IsOpen U) (cu : ContinuousOn u U) (m : MV U u)
    {a : E n} (ha : a ∈ U) :
    ∃ f : E n → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) f ∧ f =ᶠ[𝓝 a] u := by
  obtain ⟨r,hr,sub⟩ := nhds_basis_closedBall.mem_iff.mp (op.mem_nhds ha)
  let b : ContDiffBump a := ⟨r/2,r,by positivity,by linarith⟩
  let g := fun z => b z * u z
  have cg : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases h : z ∈ U
    · exact b.continuous.continuousAt.mul (cu.continuousAt (op.mem_nhds h))
    have d : r < dist z a := lt_of_not_ge fun l => h (sub (mem_closedBall.mpr l))
    apply (continuousAt_const (y := (0:ℝ))).congr
    filter_upwards [(continuous_id.dist (continuous_const (y := a))).continuousAt.eventually
      (lt_mem_nhds d)] with y hy
    exact (mul_eq_zero_of_left (b.zero_of_le_dist (le_of_lt hy)) _).symm
  let R := r/4
  have p : 0 < R := by unfold R; positivity
  have hs : HasCompactSupport (bump (n := n) R) := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R)
    intro z hz
    exact ball_subset_closedBall (Classical.byContradiction fun h => hz (bumpOff p z h))
  let C := ∫ z : E n, bump R z
  have cp : 0 < C := integral_pos_of_integrable_nonneg_ne_zero
    (bumpSmooth R).continuous ((bumpSmooth R).continuous.integrable_of_hasCompactSupport hs)
    (fun _ => expNegInvGlue.nonneg _) (x := 0)
    (expNegInvGlue.pos_of_pos (by simp : 0 < 1 - ‖R⁻¹ • (0 : E n)‖^2)).ne'
  let F := convolution g (bump R) (ContinuousLinearMap.mul ℝ ℝ) volume
  have sf : ContDiff ℝ (↑(⊤ : ℕ∞)) F := hs.contDiff_convolution_right _
    cg.locallyIntegrable (bumpSmooth R)
  refine ⟨fun z => F z / C,sf.div_const _,?_⟩
  filter_upwards [ball_mem_nhds a p] with x hx
  have eq {y} (h : y ∈ closedBall x R) : g y = u y ∧ y ∈ U := by
    have d := (dist_triangle y x a).trans (add_le_add (mem_closedBall.mp h) (mem_ball.mp hx).le)
    have i : y ∈ closedBall a b.rIn := mem_closedBall.mpr (d.trans (show r/4+r/4 ≤ r/2 by linarith))
    exact ⟨by simp [g,b.one_of_mem_closedBall i],sub (closedBall_subset_closedBall b.rIn_lt_rOut.le i)⟩
  have ex := (eq (mem_closedBall_self p.le)).1
  have l : F x = g x * C := by
    apply smoothMean cg p
    intro t ht st
    have i := closedBall_subset_closedBall (x := x) st.le
    rw [ex,← m x t ht (fun _ h => (eq (i h)).2)]
    exact setIntegral_congr_fun measurableSet_ball fun y h => (eq (i (ball_subset_closedBall h))).1
  exact (congrArg (· / C) l).trans (by rw [mul_div_cancel_right₀ _ cp.ne',ex])

/-- ana.pde.mean-value.proof, part (b). Local smooth convolution and the
limit at zero of the weighted Laplacian integral. -/
theorem converse (op : IsOpen U) (cu : ContinuousOn u U) (m : MV U u) :
    ContDiffOn ℝ (↑(⊤ : ℕ∞)) u U ∧ Harm U u := by
  constructor
  · intro x hx
    obtain ⟨f,cf,eq⟩ := smoothed op cu m hx
    exact (cf.contDiffAt.congr_of_eventuallyEq eq.symm).contDiffWithinAt
  intro x hx
  obtain ⟨f,cf,eq⟩ := smoothed op cu m hx
  have c2 : ContDiff ℝ 2 f := cf.of_le (by simp)
  refine ⟨c2.contDiffAt.congr_of_eventuallyEq eq.symm,?_⟩
  let L := fun z => ∑ i, D (D f i) i z
  have cL : Continuous L := by
    apply continuous_finsetSum
    intro i _
    exact ((smoothD c2 i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  let A := fun t : ℝ => ∫ y in B n, L (x+t • y) * w y
  have ca : Continuous A := by
    have bd : closedBall (0:E n) 1 =ᵐ[volume] B n := by
      have h : ∀ᵐ y : E n, ‖y‖ ≠ 1 := by
        rw [ae_iff]
        simpa [sphere] using Measure.addHaar_sphere (volume : Measure (E n)) 0 1
      filter_upwards [h] with y hy
      simp [B,le_iff_lt_or_eq,hy]
    unfold A
    rw [← Measure.restrict_congr_set bd]
    exact continuous_parametric_integral_of_continuous
      (f := fun t : ℝ => fun y => L (x+t • y) * w y)
      (by unfold Function.uncurry w; fun_prop) (isCompact_closedBall _ _)
  obtain ⟨r,hr,h⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem (op.mem_nhds hx) (show {z | f z = u z} ∈ 𝓝 x from eq))
  have az : A =ᶠ[𝓝[>] 0] fun _ => 0 := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr)] with t pt st
    have same : (fun s : ℝ => ∫ y in B n, f (x+s • y)) =ᶠ[𝓝 t]
        fun _ => volume.real (B n) * u x := by
      filter_upwards [Ioo_mem_nhds (show 0 < t from pt) (show t < r from st)] with s hs
      have i := (closedBall_subset_closedBall (x := x) hs.2.le).trans h
      apply mul_left_cancel₀ (pow_ne_zero n hs.1.ne')
      rw [← fixedScale f x hs.1,← m x s hs.1 (fun _ hz => (i hz).1)]
      exact setIntegral_congr_fun measurableSet_ball fun y hy => (i (ball_subset_closedBall hy)).2
    have d := ((weighted c2 x t).congr_of_eventuallyEq same.symm).unique
      (hasDerivAt_const t (volume.real (B n) * u x))
    simp_rw [mul_assoc,integral_const_mul] at d
    exact (mul_eq_zero.mp d).resolve_left (ne_of_gt pt)
  have z : A 0 = 0 := tendsto_nhds_unique (ca.continuousWithinAt (s := Ioi 0) (x := 0))
    (tendsto_const_nhds.congr' az.symm)
  have wp : 0 < ∫ y in B n, w y := by
    have cw : Continuous (w (n := n)) := by unfold w; fun_prop
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
      simp [w,min_eq_right (show 1 ≤ ‖y‖ by simpa [B] using hy)])]
    have hs : HasCompactSupport (w (n := n)) := by
      apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1)
      intro y hy
      by_contra hn
      exact hy (by simp [w,min_eq_right (show 1 ≤ ‖y‖ from (by simpa using hn : 1 < ‖y‖).le)])
    apply integral_pos_of_integrable_nonneg_ne_zero cw (cw.integrable_of_hasCompactSupport hs)
      _ (x := 0) (by norm_num [w])
    intro y
    change 0 ≤ w y
    unfold w
    nlinarith [min_le_right ‖y‖ (1:ℝ),le_min (norm_nonneg y) zero_le_one]
  simp only [A,zero_smul,add_zero,integral_const_mul] at z
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) ((mul_eq_zero.mp z).resolve_right wp.ne')
  have d : D u i =ᶠ[𝓝 x] D f i := (eq.symm.fderiv (𝕜 := ℝ)).mono fun _ e' => congrArg (· (e i)) e'
  exact congrArg (· (e i)) (d.fderiv_eq (𝕜 := ℝ))

/-- ana.pde.mean-value.proof. Both mean identities and the smooth harmonic converse.
The two integrals are written after multiplication by their normalizing volumes. -/
theorem meanValue (op : IsOpen U) :
    (Harm U u → MV U u ∧ ∀ x : E n, ∀ r : ℝ, 0 < r → closedBall x r ⊆ U →
      surface (fun y => u (x+y)) r = (n:ℝ) * volume.real (B n) * u x) ∧
    (ContinuousOn u U → MV U u → ContDiffOn ℝ (↑(⊤ : ℕ∞)) u U ∧ Harm U u) :=
  ⟨fun h => ⟨fun _ _ hr sub => (means op h hr sub).1,
    fun _ _ hr sub => (means op h hr sub).2⟩,converse op⟩

end Arche.Lessons.Pde.MeanValue
