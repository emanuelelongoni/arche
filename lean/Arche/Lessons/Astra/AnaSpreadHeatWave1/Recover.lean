import Arche.Lessons.Pde.HeatSolution
import Arche.Lessons.Pde.HeatUnique
import Arche.Lessons.ComplexAnalysis.Morera

open Real Set Filter Topology MeasureTheory ProbabilityTheory Metric
open Arche.Lessons.Pde Arche.Lessons.ComplexAnalysis.Morera
open scoped NNReal ContDiff
noncomputable section
namespace Arche.Lessons.Astra.AnaSpreadHeatWave1.Recover

def T (t : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  ∫ y : ℝ, (4*π*t)^(-(1:ℝ)/2) * Real.exp (-(x-y)^2/(4*t)) * f y

def var (t : ℝ) := (2*t).toNNReal

lemma T_prob {t : ℝ} (ht : 0 < t) (f : ℝ → ℝ) (x : ℝ) :
    T t f x = ∫ y, f y ∂gaussianReal x (var t) := by
  have v : (var t : ℝ) = 2*t := Real.coe_toNNReal _ (by positivity)
  have nz : var t ≠ 0 := by intro h; rw [h] at v; simp at v; grind
  rw [integral_gaussianReal_eq_integral_smul nz]
  apply integral_congr_ae
  refine ae_of_all _ (fun y => ?_)
  simp only [gaussianPDFReal,smul_eq_mul,v]
  rw [show 2*π*(2*t) = 4*π*t by ring,Real.sqrt_eq_rpow,neg_div,Real.rpow_neg (by positivity),
    show 2*(2*t) = 4*t by ring,sub_sq_comm y x]

lemma later {t s : ℝ} (ht : 0 < t) (hs : t < s) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) {B C : ℝ}
    (bf : ∀ y, |f y| ≤ B) (bg : ∀ y, |g y| ≤ C)
    (h : T t f = T t g) (x : ℝ) : T s f x = T s g x := by
  let μ := gaussianReal x (var (s-t))
  let ν := gaussianReal 0 (var t)
  have add : μ ∗ ν = gaussianReal x (var s) := by
    unfold μ ν
    rw [gaussianReal_conv_gaussianReal,add_zero]
    congr 1
    ext
    simp [var, Real.toNNReal_of_nonneg (show 0 ≤ 2 * (s-t) by linarith),
      Real.toNNReal_of_nonneg (show 0 ≤ 2*t by linarith),Real.toNNReal_of_nonneg (show 0 ≤ 2*s by linarith)]
    ring
  have ii {u : ℝ → ℝ} (c : Continuous u) {M : ℝ} (b : ∀ y, |u y| ≤ M) : Integrable u (μ ∗ ν) :=
    (integrable_const M).mono' c.aestronglyMeasurable (ae_of_all _ b)
  have shift (z : ℝ) (u : ℝ → ℝ) (c : Continuous u) :
      (∫ y, u (z+y) ∂ν) = T t u z := by
    rw [T_prob ht, ← integral_map (by fun_prop : AEMeasurable (fun y => z+y) ν) c.aestronglyMeasurable]
    simp [ν,gaussianReal_map_const_add]
  rw [T_prob (ht.trans hs),T_prob (ht.trans hs),← add, integral_conv (ii hf bf), integral_conv (ii hg bg)]
  apply integral_congr_ae
  exact ae_of_all _ (fun z => by dsimp only; rw [shift z f hf,shift z g hg,h])

def lift (f : ℝ → ℝ) (x : Fin 1 → ℝ) := f (x 0)

lemma T_heat (t : ℝ) (f : ℝ → ℝ) (x : Fin 1 → ℝ) :
    T t f (x 0) = HeatSolution.heat (lift f) x t := by
  unfold T HeatSolution.heat
  rw [← (volume_preserving_funUnique (Fin 1) ℝ).integral_comp']
  apply integral_congr_ae
  refine ae_of_all _ (fun y => ?_)
  simp [HeatSolution.bell,lift,MeasurableEquiv.funUnique]


def H : Set ℂ := {z | 0 < z.re}
lemma oH : IsOpen H := isOpen_lt continuous_const Complex.continuous_re
lemma cvH : Convex ℝ H := by
  intro z hz w hw a b ha hb hab
  change 0 < z.re at hz
  change 0 < w.re at hw
  change 0 < (a • z + b • w).re
  simp only [Complex.add_re, Complex.real_smul, Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]
  rcases ha.eq_or_lt with rfl|ha
  · simp at hab; subst b; simpa
  · positivity

def G (f : ℝ → ℝ) (x : ℝ) (z : ℂ) (y : ℝ) : ℂ :=
  Complex.exp (-(((x-y)^2/4 : ℝ):ℂ) * z⁻¹) * f y

lemma ip {z : ℂ} (hz : z ∈ H) : 0 < z⁻¹.re := by
  have h : 0 < z.re := hz
  rw [Complex.inv_re]
  exact div_pos h (Complex.normSq_pos.mpr (by intro e; simp [e] at h))

variable {f : ℝ → ℝ} {M : ℝ}
lemma normG (b : ∀ y, |f y| ≤ M) (x : ℝ) (z : ℂ) (y : ℝ) :
    ‖G f x z y‖ ≤ Real.exp (-(z⁻¹.re/4)*(x-y)^2) * M := by
  simp only [G,norm_mul, Complex.norm_exp,Complex.norm_real,Real.norm_eq_abs,Complex.mul_re,
    Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,neg_zero,zero_mul,sub_zero]
  rw [show -((x-y)^2/4)*z⁻¹.re = -(z⁻¹.re/4)*(x-y)^2 by ring]
  exact mul_le_mul_of_nonneg_left (b _) (exp_pos _).le

lemma diffG (x y : ℝ) : DifferentiableOn ℂ (fun z => G f x z y) H := by
  intro z hz
  have nz : z ≠ 0 := by intro e; subst z; simp [H] at hz
  unfold G
  fun_prop

def box (n : ℕ) := Icc (-(n:ℝ)) n

lemma trunc (c : Continuous f) (b : ∀ y, |f y| ≤ M) (x : ℝ) (n : ℕ) :
    DifferentiableOn ℂ (fun z => ∫ y in box n, G f x z y) H := by
  have b0 : 0 ≤ M := (abs_nonneg _).trans (b 0)
  have gb (z) (hz : z ∈ H) (y) : ‖G f x z y‖ ≤ M := by
    refine (normG b _ _ _).trans (mul_le_of_le_one_left b0 (exp_le_one_iff.mpr ?_))
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg (ip hz).le (by norm_num))) (sq_nonneg _)
  refine morera oH (continuousOn_of_dominated (bound := fun _ => M)
    (fun z _ => (by unfold G; fun_prop : Continuous (G f x z)).aestronglyMeasurable)
    (fun z hz => ae_of_all _ (gb z hz))
    (by unfold box; exact integrable_const _)
    (ae_of_all _ (fun y => (diffG x y).continuousOn))) ?_
  have edgeE (a b : ℂ) (ha : a ∈ H) (hb : b ∈ H) :
      edge (fun z => ∫ y in box n, G f x z y) a b =
        ∫ y in box n, edge (fun z => G f x z y) a b ∧
      IntegrableOn (fun y => edge (fun z => G f x z y) a b) (box n) := by
    let Lm := fun t : ℝ => AffineMap.lineMap a b t
    let F := fun (t y : ℝ) => (b-a) * G f x (Lm t) y
    have i : Integrable (Function.uncurry F)
        ((volume.restrict (Icc 0 1)).prod (volume.restrict (box n))) := by
      rw [Measure.prod_restrict]
      apply ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      intro p hp
      have h : Lm p.1 ∈ H := cvH.segment_subset ha hb (lineMap_mem_segment ℝ a b hp.1)
      have nz : Lm p.1 ≠ 0 := by intro e; simp [e,H] at h
      have cm : Continuous Lm := AffineMap.lineMap_continuous
      unfold Function.uncurry F G
      fun_prop
    have form (g : ℂ → ℂ) : edge g a b = ∫ t in Icc 0 1, (b-a)*g (Lm t) := by
      rw [edge,curveIntegral_segment,intervalIntegral.integral_of_le zero_le_one,integral_Icc_eq_integral_Ioc]
      simp [L,Lm]
    simp_rw [form]
    simp_rw [← integral_const_mul]
    exact ⟨integral_integral_swap i,i.integral_prod_right⟩
  intro V sub cv a ha b hb d hd
  obtain ⟨ab,iab⟩ := edgeE a b (sub ha) (sub hb)
  obtain ⟨bd,ibd⟩ := edgeE b d (sub hb) (sub hd)
  rw [ab,bd,(edgeE a d (sub ha) (sub hd)).1,← integral_add iab ibd]
  refine integral_congr_ae (ae_of_all _ (fun y => ?_))
  refine cv.curveIntegral_segment_add_eq_of_hasFDerivWithinAt_symmetric
    («ω» := L ∘ fun z => G f x z y) (fun z hz =>
      (L.hasFDerivAt.comp_hasDerivWithinAt z (((diffG x y).mono sub) z hz).hasDerivWithinAt).restrictScalars ℝ)
    ?_ ha hb hd
  intro w hw u _ v _
  simp [L,mul_left_comm]

def Mtime (f : ℝ → ℝ) (x : ℝ) (z : ℂ) :=
  (4*(π:ℂ)*z)^((-(1:ℝ)/2:ℝ):ℂ) * ∫ y, G f x z y

lemma onReal (x : ℝ) {t : ℝ} (ht : 0 < t) :
    Mtime f x t = T t f x := by
  unfold Mtime T
  rw [show 4*(π:ℂ)* t = ((4*π*t:ℝ):ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow (by positivity),← integral_const_mul,←integral_complex_ofReal]
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  simp only [G,Complex.ofReal_mul,Complex.ofReal_exp]
  push_cast
  ring_nf

lemma analytic (c : Continuous f) (b : ∀ y, |f y| ≤ M) (x : ℝ) :
    AnalyticOnNhd ℂ (Mtime f x) H := by
  apply DifferentiableOn.analyticOnNhd _ oH
  apply DifferentiableOn.mul
  · intro z hz
    have h : 0 < z.re := hz
    apply DifferentiableAt.differentiableWithinAt
    apply DifferentiableAt.cpow_const (by fun_prop)
    apply Complex.mem_slitPlane_iff.mpr
    left
    simp [Complex.mul_re]
    positivity
  refine (uniformLimit oH (trunc c b x) ?_).1
  intro z r hr hD
  let D := closedBall z r
  have ci : ContinuousOn (fun w : ℂ => w⁻¹.re/4) D := by
    intro w hw
    have h : 0 < w.re := hD hw
    have nz : w ≠ 0 := by intro e; simp [e] at h
    fun_prop
  obtain ⟨w,hw,low⟩ := (isCompact_closedBall z r).exists_isMinOn
    ⟨z,mem_closedBall_self hr⟩ ci
  let A := fun y : ℝ => Real.exp (-(w⁻¹.re/4)*(x-y)^2) * M
  have i : Integrable A := ((integrable_exp_neg_mul_sq
    (div_pos (ip (hD hw)) (by norm_num : (0:ℝ)<4))).comp_sub_left x).mul_const M
  have B (v : ℂ) (hv : v ∈ D) (y) : ‖G f x v y‖ ≤ A y := by
    have m : 0 ≤ M := (abs_nonneg _).trans (b y)
    exact (normG b _ _ _).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (low hv)) (sq_nonneg _))) m)
  have lim : Tendsto (fun n => ∫ y in (box n)ᶜ, A y) atTop (𝓝 0) := by
    have e : ⋂ n, (box n)ᶜ = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro y hy
      obtain ⟨n,hn⟩ := exists_nat_gt |y|
      exact (mem_iInter.mp hy n) (abs_le.mp hn.le)
    have h := tendsto_setIntegral_of_antitone (s := fun n => (box n)ᶜ)
      (fun n => measurableSet_Icc.compl)
      (fun _ _ hn => compl_subset_compl.mpr (Icc_subset_Icc (neg_le_neg (by exact_mod_cast hn))
        (by exact_mod_cast hn))) ⟨0,i.integrableOn⟩
    rw [e,setIntegral_empty] at h
    exact h
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε he
  filter_upwards [lim.eventually (gt_mem_nhds he)] with n hn
  intro v hv
  have ig : Integrable (G f x v) := i.mono'
    (by unfold G; fun_prop : Continuous (G f x v)).aestronglyMeasurable (ae_of_all _ (B v hv))
  rw [dist_eq_norm,← integral_add_compl (s := box n) measurableSet_Icc ig,add_sub_cancel_left]
  exact lt_of_le_of_lt (norm_integral_le_of_norm_le i.integrableOn (ae_of_all _ (B v hv))) hn

theorem inject {t : ℝ} (ht : 0 < t) {g : ℝ → ℝ}
    (cf : Continuous f) (cg : Continuous g) {N : ℝ}
    (bf : ∀ y, |f y| ≤ M) (bg : ∀ y, |g y| ≤ N)
    (h : T t f = T t g) : f = g := by
  funext x
  have tp : Tendsto Complex.ofReal (𝓝[>] t) (𝓝[≠] (t:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(Complex.continuous_ofReal.tendsto t).mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact fun e => (show t < s from hs).ne' (Complex.ofReal_injective e)
  have id := (analytic cf bf x).eqOn_of_preconnected_of_frequently_eq (analytic cg bg x)
    cvH.isPreconnected (show (t:ℂ) ∈ H from ht)
    (tp.frequently (Eventually.frequently (by
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hts : t < s := hs
      rw [onReal x (ht.trans hts),onReal x (ht.trans hts),later ht hts cf cg bf bg h x])))
  have recover {u : ℝ → ℝ} (c : Continuous u) {B : ℝ} (b : ∀ y, |u y| ≤ B) :
      Tendsto (fun s => T s u x) (𝓝[>] 0) (𝓝 (u x)) := by
    let X : Fin 1 → ℝ := fun _ => x
    have e := HeatSolution.convergence (f := lift u) (c.comp (continuous_apply _))
      (fun y => b (y 0)) (Bornology.isBounded_singleton (x := X))
    exact (e.tendsto_at (mem_singleton X)).congr' (Eventually.of_forall fun s => (T_heat s u X).symm)
  apply tendsto_nhds_unique (recover cf bf)
  apply (recover cg bg).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have e := id (show (s:ℂ) ∈ H from hs)
  rw [onReal x hs,onReal x hs] at e
  exact Complex.ofReal_injective e.symm

/-- The rescaled formula makes continuity across the initial time transparent. -/
def W (f : ℝ → ℝ) (x t : ℝ) : ℝ :=
  ∫ z : Fin 1 → ℝ, HeatKernel.K 1 z * f (x - √t * z 0)

lemma W0 (x : ℝ) : W f x 0 = f x := by
  unfold W
  simp only [sqrt_zero,zero_mul,sub_zero,integral_mul_const]
  have e : ∫ z : Fin 1 → ℝ, HeatKernel.K 1 z = 1 := HeatKernel.mass 1 one_pos
  rw [e,one_mul]

lemma Wpos {t : ℝ} (ht : 0 < t) (x : ℝ) : W f x t = T t f x :=
  ((T_heat t f (fun _ => x)).trans (HeatSolution.rescaled _ _ ht)).symm

lemma Wcont (c : Continuous f) (b : ∀ y, |f y| ≤ M) :
    Continuous (Function.uncurry (W f)) := by
  have k : Continuous (HeatKernel.K 1 : (Fin 1 → ℝ) → ℝ) := HeatSolution.K_cont
  exact continuous_of_dominated (F := fun z : ℝ × ℝ => fun v : Fin 1 → ℝ =>
    HeatKernel.K 1 v * f (z.1 - √z.2 * v 0))
    (fun z => (by fun_prop : Continuous (fun v : Fin 1 → ℝ =>
      HeatKernel.K 1 v * f (z.1 - √z.2 * v 0))).aestronglyMeasurable)
    (fun z => ae_of_all _ fun v => by
      rw [norm_mul,Real.norm_of_nonneg (HeatSmooth.K_pos one_pos _).le]
      exact mul_le_mul_of_nonneg_left (b _) (HeatSmooth.K_pos one_pos _).le)
    ((HeatSolution.K_int (n := 1) one_pos).mul_const M)
    (ae_of_all _ (fun v => by fun_prop))

lemma Wpde (c : Continuous f) (b : ∀ y, |f y| ≤ M) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    ContDiff ℝ 2 (fun y => W f y t) ∧ HasDerivAt (W f x)
      (deriv (deriv (fun y => W f y t)) x) t := by
  let P := fun y : ℝ => fun _ : Fin 1 => y
  have eq (y : ℝ) {s} (hs : 0 < s) : W f y s = HeatSolution.heat (lift f) (P y) s :=
    (Wpos (f := f) hs y).trans (T_heat s f (P y))
  obtain ⟨sm,d,_⟩ := HeatSolution.heatKernel (lift f) (c.comp (continuous_apply _)) ⟨M,fun y => b (y 0)⟩
  have e : (fun y => W f y t) = (fun y => HeatSolution.heat (lift f) (P y) t) :=
    funext (fun y => eq y ht)
  rw [e]
  constructor
  · have cp : ContDiff ℝ 2 (fun y : ℝ => (P y,t)) := by unfold P; fun_prop
    let D : Set ((Fin 1 → ℝ) × ℝ) := {z | 0 < z.2}
    have o : IsOpen D := isOpen_lt continuous_const continuous_snd
    have v : ContDiffOn ℝ 2 (fun z : (Fin 1 → ℝ) × ℝ => HeatSolution.heat (lift f) z.1 z.2) D :=
      sm.of_le (by simp)
    apply contDiff_iff_contDiffAt.mpr
    intro y
    have hd := v.contDiffAt (o.mem_nhds (show (P y,t) ∈ D from ht))
    have e' := hd.comp y (f := fun y : ℝ => (P y,t)) cp.contDiffAt
    exact e'
  · have h := d (P x) t ht
    have hP : (fun s => Function.update (P x) 0 s) = P := by
      funext s i
      fin_cases i
      simp [P]
    rw [Fin.sum_univ_one] at h
    simp_rw [show ∀ s, Function.update (P x) 0 s = P s from congrFun hP] at h
    exact h.congr_of_eventuallyEq ((lt_mem_nhds ht).mono fun s hs => eq x hs)

lemma compare (u : ℝ → ℝ → ℝ) (c : Continuous (Function.uncurry u))
    (b : ∀ x t, 0 ≤ t → |u x t| ≤ M) (z : ∀ x, u x 0 = 0)
    (pde : ∀ x t, 0 < t → ContDiff ℝ 2 (fun y => u y t) ∧
      HasDerivAt (u x) (deriv (deriv (fun y => u y t)) x) t)
    (x t : ℝ) (ht : 0 < t) : u x t = 0 := by
  let U := fun (v : HeatUnique.Space 1) => u (v 0)
  let d := fun (v : HeatUnique.Space 1) (r : ℝ) (_ : Fin 1) => deriv (deriv (fun y => u y r)) (v 0)
  have C : Continuous (Function.uncurry U) :=
    c.comp (show Continuous (fun p : HeatUnique.Space 1 × ℝ => (p.1 0,p.2)) by fun_prop)
  have eq (v : HeatUnique.Space 1) (r : ℝ) (i : Fin 1) :
      HeatUnique.line U v r i = (fun s => u (v 0 + s) r) := by
    fin_cases i
    funext s
    simp [U,HeatUnique.line,HeatUnique.axis]
  refine HeatUnique.unique U t M d C.continuousOn (fun v r hr => b _ _ hr.1)
    (fun v => z _) ?_ (WithLp.toLp 2 (fun _ => x)) t ⟨ht.le,le_rfl⟩
  intro v r hr _
  obtain ⟨sm,h⟩ := pde (v 0) r hr
  have hd := sm.differentiable (by norm_num)
  refine ⟨fun i s => ?_,fun i => ?_,?_⟩
  · rw [eq]
    exact ((hd _).hasDerivAt.comp_const_add (v 0) s).differentiableAt
  · rw [eq]
    let F := fun y => u y r
    rw [show deriv (fun s => u (v 0 + s) r) = fun s => deriv F (v 0 + s) from
      funext (deriv_comp_const_add F (v 0))]
    have D := (sm.differentiable_deriv_two (v 0 + 0)).hasDerivAt.comp_const_add (v 0) 0
    rw [add_zero] at D
    exact D
  · rw [Fin.sum_univ_one]; exact h.hasDerivWithinAt

def wave (k x t : ℝ) := exp (-k^2*t) * sin (k*x)

lemma waveEq (k x t : ℝ) :
    HasDerivAt (wave k x) (deriv (deriv (fun y => wave k y t)) x) t := by
  have first : deriv (fun y => wave k y t) = fun y => exp (-k^2*t) * (cos (k*y)*k) := by
    funext y
    simpa only [mul_one] using! ((((hasDerivAt_id' y).const_mul k).sin).const_mul (exp (-k^2*t))).deriv
  have second := ((((hasDerivAt_id' x).const_mul k).cos.mul_const k).const_mul (exp (-k^2*t))).deriv
  rw [first]
  convert (((hasDerivAt_id' t).const_mul (-k^2)).exp.mul_const (sin (k*x))) using 1
  · rfl
  rw [second]; ring

lemma sine (k x t : ℝ) (ht : 0 < t) :
    T t (fun y => sin (k*y)) x = exp (-k^2*t) * sin (k*x) := by
  let g := fun y => sin (k*y)
  have cg : Continuous g := by unfold g; fun_prop
  have bg : ∀ y, |g y| ≤ 1 := fun y => abs_sin_le_one _
  let v := fun y s => W g y s - wave k y s
  have C : Continuous (Function.uncurry v) :=
    (Wcont cg bg).sub (show Continuous (Function.uncurry (wave k)) by unfold Function.uncurry wave; fun_prop)
  have B (y s : ℝ) (hs : 0 ≤ s) : |v y s| ≤ 2 := by
    have u : |W g y s| ≤ 1 := by
      rcases hs.eq_or_lt with h|h
      · rw [← h,W0]; exact bg _
      · rw [Wpos h, T_heat s g (fun _ => y)]
        exact HeatSolution.bound (f:=lift g) (fun z => bg (z 0)) _ h
    have w : |wave k y s| ≤ 1 := by
      rw [wave,abs_mul,abs_of_pos (exp_pos _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) hs))).trans (abs_sin_le_one _)
    exact (abs_sub _ _).trans (by linarith)
  have H : v x t = 0 := by
    refine compare v C B (fun y => by simp [v,W0,g,wave]) ?_ x t ht
    intro y s hs
    obtain ⟨cw,dw⟩ := Wpde cg bg hs y
    have cv : ContDiff ℝ 2 (fun z => wave k z s) := by unfold wave; fun_prop
    refine ⟨cw.sub cv,?_⟩
    have d1 := cw.differentiable (by norm_num)
    have d2 := cv.differentiable (by norm_num)
    have sub : deriv (fun z => v z s) =
        fun z => deriv (fun a => W g a s) z - deriv (fun a => wave k a s) z :=
      funext (fun z => deriv_fun_sub (d1 z) (d2 z))
    rw [sub, deriv_fun_sub (cw.differentiable_deriv_two y) (cv.differentiable_deriv_two y)]
    exact dw.sub (waveEq _ _ _)
  unfold v at H
  rw [Wpos ht] at H
  exact sub_eq_zero.mp H

theorem certificate {t : ℝ} (ht : 0 < t) :
    (∀ f g : ℝ → ℝ, Continuous f → Continuous g →
      (∃ B, ∀ x, |f x| ≤ B) → (∃ C, ∀ x, |g x| ≤ C) →
      T t f = T t g → f = g) ∧
    (∀ k x : ℝ, T t (fun y => sin (k*y)) x = exp (-k^2*t)*sin (k*x)) ∧
    ∀ ε : ℝ, 0 < ε → ∃ f : ℝ → ℝ, Continuous f ∧ (∀ x, |f x| ≤ 1) ∧
      (⨆ x, |f x|) = 1 ∧ (⨆ x, |T t f x|) < ε := by
  refine ⟨?_,fun k x => sine k x t ht,?_⟩
  · rintro f g cf cg ⟨_,bf⟩ ⟨_,bg⟩ h
    exact inject ht cf cg bf bg h
  intro ε he
  obtain ⟨k,hk⟩ := exists_gt (max 1 (-Real.log ε / t))
  have kp : 1 < k := (le_max_left _ _).trans_lt hk
  have kk : -Real.log ε < k*t := (div_lt_iff₀ ht).mp ((le_max_right _ _).trans_lt hk)
  have kn : k ≠ 0 := by linarith
  have small : exp (-k^2*t) < ε := by
    rw [← Real.lt_log_iff_exp_lt he]
    nlinarith [mul_lt_mul_of_pos_right (show k < k^2 by nlinarith) ht]
  refine ⟨fun x => sin (k*x),by fun_prop,fun _ => abs_sin_le_one _,le_antisymm
    (ciSup_le (fun _ => abs_sin_le_one _)) ?_,lt_of_le_of_lt (ciSup_le ?_) small⟩
  · have h : BddAbove (range (fun x => |sin (k*x)|)) :=
      ⟨1, by rintro _ ⟨x,rfl⟩; exact abs_sin_le_one _⟩
    have e := le_ciSup h ((π/2)/k)
    rwa [show k*(π/2/k) = π/2 by field_simp,sin_pi_div_two,abs_one] at e
  · intro x
    rw [sine k x t ht,abs_mul, abs_of_pos (exp_pos _)]
    exact mul_le_of_le_one_right (exp_pos _).le (abs_sin_le_one _)

end Arche.Lessons.Astra.AnaSpreadHeatWave1.Recover
