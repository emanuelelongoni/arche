import Arche.Lessons.Astra.AnaSpreadHeatWave1.SpaceMean
open Filter Topology
namespace Arche.Lessons.Astra.AnaSpreadHeatWave1.SpacePush
open MeasureTheory Metric Set Arche.Lessons.Pde.MeanValue
open SpaceDefs SpaceMean
noncomputable section
set_option maxHeartbeats 800000
abbrev X := E 3
abbrev Z := X × ℝ
variable {h : X → ℝ} {c : ℝ}

def mean (c : ℝ) (h : X → ℝ) (z : Z) := m h z.1 (c*z.2)
def push (c : ℝ) (h : X → ℝ) (z : Z) := z.2 * mean c h z

lemma smooth {n : ℕ} (ch : ContDiff ℝ n h) (c : ℝ) : ContDiff ℝ n (mean c h) := by
  let F := fun (z : Z) (a : X) => h (z.1 + (c*z.2) • a)
  let μ := (σ 3).map (fun a : S 3 => a.val)
  have sm : ContDiff ℝ (n : ℕ) F.uncurry := by unfold Function.uncurry F; fun_prop
  have eq (z : Z) : (∫ a in sphere (0:X) 1, F z a ∂μ) = (∫ a : S 3, F z a.val ∂σ 3) := by
    rw [← integral_indicator isClosed_sphere.measurableSet]
    unfold μ
    rw [integral_map measurable_subtypeVal.aemeasurable
      ((show Continuous (F z) by unfold F; have := ch.continuous; fun_prop).aestronglyMeasurable.indicator
        isClosed_sphere.measurableSet)]
    exact integral_congr_ae (ae_of_all _ fun a => indicator_of_mem a.property _)
  have p := ContDiff.parametric_integral (𝕜 := ℝ) (f := F) (μ := μ)
    (isCompact_sphere (0:X) 1) (Subset.refl _) (measure_ne_top _ _) sm
  simp_rw [eq] at p
  exact p.div_const _

lemma ps {n : ℕ} (ch : ContDiff ℝ n h) (c : ℝ) : ContDiff ℝ n (push c h) :=
  contDiff_snd.mul (smooth ch c)

lemma dspace (ch : ContDiff ℝ 1 h) (t : ℝ) (i : Fin 3) :
    D (fun x => m h x t) i = fun x => m (D h i) x t := by
  funext x
  let F := fun (y : X) (a : S 3) => h (y + t • a.val)
  have d (a : S 3) (y : X) : HasFDerivAt (fun b => F b a) (fderiv ℝ h (y+t • a.val)) y :=
    ((ch.differentiable one_ne_zero _).hasFDerivAt.comp y
      ((hasFDerivAt_id (𝕜 := ℝ) y).add_const (t • a.val)))
  have c := ch.continuous_fderiv one_ne_zero
  have cp : Continuous (fun z : X × S 3 => z.1 + t • z.2.val) :=
    continuous_fst.add ((continuous_const (y := t)).smul (show Continuous (fun z : X × S 3 => z.2.val) from continuous_subtypeVal.comp continuous_snd))
  have g := hasFDerivAt_integral_of_continuousOn_fderiv (μ := σ 3) (𝕜 := ℝ)
    (F := F) (univ_mem : univ ∈ 𝓝 x) isCompact_univ MeasurableSet.univ
    (measure_ne_top _ _) (Subset.refl _)
    (ch.continuous.comp cp).continuousOn
    (fun a _ y _ => (d a y).differentiableAt.differentiableWithinAt)
    (by simp_rw [fun z : X × S 3 => (d z.2 z.1).fderiv]; exact (c.comp cp).continuousOn)
  simp only [Measure.restrict_univ,fun a => (d a x).fderiv] at g
  have l : Integrable (fun a : S 3 => fderiv ℝ h (x+t • a.val)) (σ 3) :=
    (show Continuous (fun a : S 3 => fderiv ℝ h (x+t • a.val)) by fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold D m
  simp only [div_eq_mul_inv]
  erw [(g.mul_const ((σ 3).real univ)⁻¹).fderiv]
  simp [ContinuousLinearMap.integral_apply l,mul_comm]

lemma lapPush (ch : ContDiff ℝ 2 h) (c t : ℝ) (x : X) :
    lap (fun y => push c h (y,t)) x = t * m (lap h) x (c*t) := by
  have d {k : X → ℝ} (ck : ContDiff ℝ 1 k) (i : Fin 3) :
      D (fun y => push c k (y,t)) i = fun y => push c (D k i) (y,t) := by
    funext y
    have a : DifferentiableAt ℝ (fun z => m k z (c*t)) y :=
      ((smooth ck c).differentiable one_ne_zero (y,t)).comp y (f := fun z : X => (z,t)) (by fun_prop)
    change fderiv ℝ (fun z => t * m k z (c*t)) y (e i) = t * m (D k i) y (c*t)
    rw [← congrFun (dspace ck (c*t) i) y]
    unfold D
    rw [(a.hasFDerivAt.const_mul t).fderiv]
    rfl
  unfold lap
  simp_rw [fun i => d (ch.of_le (by decide)) i,fun i => d (smoothD ch i) i]
  simp only [push,mean,m,← Finset.mul_sum,← Finset.sum_div]
  rw [integral_finsetSum]
  intro i _
  have c' := (smoothD ch i).continuous_fderiv one_ne_zero
  exact (show Continuous (fun a : S 3 => D (D h i) i (x + (c*t) • a.val)) by
    unfold D; fun_prop).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma tm (ch : ContDiff ℝ 2 h) (c : ℝ) (x : X) :
    ContDiff ℝ 2 (fun s : ℝ => m h x (c*s)) := by
  change ContDiff ℝ 2 (mean c h ∘ (fun s : ℝ => (x,s)))
  exact (smooth ch c).comp (f := fun s : ℝ => (x,s)) (contDiff_const.prodMk contDiff_id)

lemma start (ch : ContDiff ℝ 2 h) (c : ℝ) (x : X) :
    HasDerivAt (fun s => push c h (x,s)) (h x) 0 := by
  simpa [push,mean,Pi.mul_def] using! ((hasDerivAt_id' (0:ℝ)).mul
    (((tm ch c x).differentiable (by decide) 0).hasDerivAt))

lemma second (ch : ContDiff ℝ 2 h) (hc : 0 < c) (x : X) (t : ℝ) (ht : 0 < t) :
    deriv (deriv (fun s => push c h (x,s))) t = c^2*(t*m (lap h) x (c*t)) := by
  let M := fun r => r * m h x r
  have cm : Differentiable ℝ M := by
    have a : ContDiff ℝ 2 (m h x) := by simpa using tm ch 1 x
    exact differentiable_id.mul (a.differentiable (by decide))
  have eq : deriv (fun s => push c h (x,s)) = fun s => deriv M (c*s) := by
    funext s
    have d := (((cm (c*s)).hasDerivAt.comp s ((hasDerivAt_id' s).const_mul c)).div_const c)
    have e : (fun s => push c h (x,s)) = fun s => M (c*s)/c := by
      funext r; unfold push mean M; field_simp
    rw [e]
    simpa [Function.comp_def,hc.ne'] using d.deriv
  rw [eq]
  have b := ((step1 ch x (mul_pos hc ht)).comp t ((hasDerivAt_id' t).const_mul c)).deriv
  exact b.trans (by ring)

lemma zeroAcc (ch : ContDiff ℝ 3 h) (hc : 0 < c) (x : X) :
    HasDerivAt (deriv (fun s => push c h (x,s))) 0 0 := by
  have a : ContDiff ℝ 2 (push c h ∘ (fun s : ℝ => (x,s))) :=
    (ps (ch.of_le (by decide) : ContDiff ℝ 2 h) c).comp
      (f := fun s : ℝ => (x,s)) (contDiff_const.prodMk contDiff_id)
  have b := (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1+1) _ from a)).2.2
  have j : ContDiff ℝ 1 (lap h) := by
    unfold lap
    apply ContDiff.sum
    intro i _
    exact smoothD ((ch.fderiv_right (m := 2) (by decide)).clm_apply
      (contDiff_const (c := e i))) i
  have z : Continuous (fun t : ℝ => c^2*(t*m (lap h) x (c*t))) :=
    continuous_const.mul (continuous_id.mul ((smooth j c).continuous.comp
      (f := fun s : ℝ => (x,s)) (continuous_const.prodMk continuous_id)))
  have q := Set.EqOn.closure (s := Ioi (0:ℝ)) (fun t ht =>
    second (ch.of_le (by decide)) hc x t ht) (contDiff_one_iff_deriv.mp b).2 z
  have h0 := q (show (0:ℝ) ∈ closure (Ioi 0) by simp)
  simp only [zero_mul,mul_zero] at h0
  nth_rw 1 [← h0]
  exact (b.differentiable one_ne_zero _).hasDerivAt
end
end Arche.Lessons.Astra.AnaSpreadHeatWave1.SpacePush
