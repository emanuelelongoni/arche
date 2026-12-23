import Arche.Lessons.OperatorSemigroups.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! `ana.semigroups.semigroup.proof`: orbits, the domain, the resolvent and uniqueness. -/

open Filter Topology Set MeasureTheory
noncomputable section
set_option linter.unusedSectionVars false
namespace Arche.Lessons.OperatorSemigroups.Semigroup
open Basic

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] (S : ContractionSemigroup 𝕜 X)

/-! ### Step 1: orbits -/

/-- The orbit, extended by `x` to negative times, so that it is continuous on `ℝ`. -/
def orb (x : X) (t : ℝ) : X := S.T (max t 0) x

lemma orb_of_nonneg {t : ℝ} (ht : 0 ≤ t) (x : X) : orb S x t = S.T t x := by
  rw [orb, max_eq_left ht]

lemma norm_orb (x : X) (t : ℝ) : ‖orb S x t‖ ≤ ‖x‖ := S.contr (le_max_right _ _) x

lemma cont_zero (x : X) : Tendsto (fun t => S.T t x) (𝓝[≥] 0) (𝓝 x) := by
  have h : ContinuousWithinAt (fun t => S.T t x) (Ioi 0) 0 := by
    simpa [ContinuousWithinAt, T_zero] using S.cont x
  simpa [ContinuousWithinAt, T_zero] using continuousWithinAt_Ioi_iff_Ici.1 h

lemma orbit_dist {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x : X) :
    ‖S.T t x - S.T s x‖ ≤ ‖S.T |t - s| x - x‖ := by
  rcases le_total s t with h | h
  · rw [abs_of_nonneg (by linarith)]; exact orbit_step S hs h x
  · rw [abs_of_nonpos (by linarith), neg_sub, norm_sub_rev]; exact orbit_step S ht h x

lemma orb_continuous (x : X) : Continuous (orb S x) := by
  rw [continuous_iff_continuousAt]
  intro t
  have h1 : Tendsto (fun r : ℝ => |max r 0 - max t 0|) (𝓝 t) (𝓝[≥] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun r => mem_Ici.2 (abs_nonneg _)⟩
    have : Continuous fun r : ℝ => |max r 0 - max t 0| := by fun_prop
    simpa using this.tendsto t
  have h2 := ((cont_zero S x).comp h1).sub_const x
  rw [sub_self] at h2
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
    (fun r => orbit_dist S (le_max_right _ _) (le_max_right _ _) x) (by simpa using h2.norm))

/-- Orbits of moving vectors: `T (u a) (y a) → T u y`. -/
lemma tendsto_T {ι : Type*} {l : Filter ι} {u : ι → ℝ} {v : ℝ} {y : ι → X} {z : X}
    (hu : Tendsto u l (𝓝 v)) (h0 : ∀ᶠ a in l, 0 ≤ u a) (hv : 0 ≤ v)
    (hy : Tendsto y l (𝓝 z)) : Tendsto (fun a => S.T (u a) (y a)) l (𝓝 (S.T v z)) := by
  have h1 : Tendsto (fun a => orb S z (u a)) l (𝓝 (S.T v z)) := by
    rw [← orb_of_nonneg S hv]; exact ((orb_continuous S z).tendsto v).comp hu
  have h2 : Tendsto (fun a => orb S (y a - z) (u a)) l (𝓝 0) :=
    squeeze_zero_norm (fun a => norm_orb S _ _)
      (by simpa using (hy.sub_const z).norm)
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine h3.congr' (h0.mono fun a ha => ?_)
  rw [orb_of_nonneg S ha, orb_of_nonneg S ha, map_sub]; abel

lemma continuousOn_T {s : Set ℝ} {u : ℝ → ℝ} {y : ℝ → X} (hu : ContinuousOn u s)
    (h0 : ∀ a ∈ s, 0 ≤ u a) (hy : ContinuousOn y s) :
    ContinuousOn (fun a => S.T (u a) (y a)) s := fun a ha =>
  tendsto_T S (hu a ha) (eventually_mem_nhdsWithin.mono h0) (h0 a ha) (hy a ha)

lemma orbit_continuousOn (x : X) : ContinuousOn (fun t => S.T t x) (Ici 0) :=
  continuousOn_T S continuousOn_id (fun _ h => h) continuousOn_const

variable {S}

/-- `T t` maps the domain to itself and commutes with the generator. -/
lemma HasGen.map {x y : X} (h : HasGen S x y) {t : ℝ} (ht : 0 ≤ t) :
    HasGen S (S.T t x) (S.T t y) := by
  refine (((S.T t).continuous.tendsto y).comp h).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have : 0 ≤ r := le_of_lt hr
  simp only [Function.comp]
  rw [(S.T t).map_smul_of_tower, map_sub, T_comm S ht this]

/-- The derivative of an orbit in the domain, one-sided at `0`. -/
lemma orbit_deriv {x y : X} (h : HasGen S x y) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => S.T s x) (S.T t y) (Ici 0) t := by
  have right : HasDerivWithinAt (fun s => S.T s x) (S.T t y) (Ici t) t := by
    rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto_slope' (by simp)]
    have h1 : Tendsto (fun r : ℝ => r - t) (𝓝[>] t) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Continuous fun r : ℝ => r - t := by fun_prop
        simpa using (this.tendsto t).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r hr
        exact mem_Ioi.2 (sub_pos.2 (mem_Ioi.1 hr))
    refine (((S.T t).continuous.tendsto y).comp (h.comp h1)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' : t < r := hr
    simp only [Function.comp, slope_def_module]
    rw [(S.T t).map_smul_of_tower, map_sub, ← S.add ht (by linarith)]
    congr 4; ring
  have left : HasDerivWithinAt (fun s => S.T s x) (S.T t y) (Icc 0 t) t := by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have mem : ∀ᶠ r in 𝓝[Icc 0 t \ {t}] t, 0 ≤ r ∧ r < t := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact ⟨hr.1.1, lt_of_le_of_ne hr.1.2 hr.2⟩
    have h1 : Tendsto (fun r : ℝ => t - r) (𝓝[Icc 0 t \ {t}] t) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Continuous fun r : ℝ => t - r := by fun_prop
        simpa using (this.tendsto t).mono_left nhdsWithin_le_nhds
      · exact mem.mono fun r hr => sub_pos.2 hr.2
    refine (tendsto_T S (tendsto_id.mono_left nhdsWithin_le_nhds)
      (mem.mono fun r hr => hr.1) ht (h.comp h1)).congr' (mem.mono fun r hr => ?_)
    simp only [Function.comp, id, slope_def_module]
    rw [(S.T r).map_smul_of_tower, map_sub, ← S.add hr.1 (by linarith [hr.2]),
      ← neg_sub t r, inv_neg, neg_smul, ← smul_neg, neg_sub]
    congr 4; ring
  have := left.union right
  rwa [Icc_union_Ici_eq_Ici ht] at this

/-- The derivative of `s ↦ T (t - s) (g s)` where `g s` lies in the domain. -/
lemma prod_deriv {t s : ℝ} (hs : s ∈ Icc 0 t) {g : ℝ → X} {g' y : X}
    (hg : HasDerivWithinAt g g' (Icc 0 t) s) (h : HasGen S (g s) y) :
    HasDerivWithinAt (fun r => S.T (t - r) (g r)) (S.T (t - s) g' - S.T (t - s) y)
      (Icc 0 t) s := by
  have h1 : HasDerivWithinAt (fun r => S.T (t - r) (g s)) (-S.T (t - s) y) (Icc 0 t) s := by
    have a : HasDerivWithinAt (fun r : ℝ => t - r) (-1) (Icc 0 t) s := by
      simpa using ((hasDerivAt_id s).const_sub t).hasDerivWithinAt
    simpa [Function.comp_def] using
      (orbit_deriv h (sub_nonneg.2 hs.2)).scomp s a fun r hr => sub_nonneg.2 hr.2
  rw [hasDerivWithinAt_iff_tendsto_slope] at h1 hg ⊢
  have h2 : Tendsto (fun r => S.T (t - r) (slope g s r)) (𝓝[Icc 0 t \ {s}] s)
      (𝓝 (S.T (t - s) g')) := by
    refine tendsto_T S ?_ ?_ (sub_nonneg.2 hs.2) hg
    · have : Continuous fun r : ℝ => t - r := by fun_prop
      exact (this.tendsto s).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr; exact sub_nonneg.2 hr.1.2
  rw [sub_eq_add_neg]
  refine (h2.add h1).congr fun r => ?_
  simp only [slope_def_module]
  rw [(S.T (t - r)).map_smul_of_tower, ← smul_add, map_sub]; congr 1; abel

/-- The fundamental theorem of calculus on `[0, t]`. -/
lemma ftc [CompleteSpace X] {t : ℝ} (ht : 0 ≤ t) {f f' : ℝ → X}
    (hf : ∀ s ∈ Icc 0 t, HasDerivWithinAt f (f' s) (Icc 0 t) s)
    (hc : ContinuousOn f' (Icc 0 t)) : ∫ s in (0 : ℝ)..t, f' s = f t - f 0 := by
  refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht
    (fun s hs => (hf s hs).continuousWithinAt) (fun s hs => ?_)
    (ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le ht]))
  exact ((hf s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)).hasDerivWithinAt

/-! ### Step 2: the domain -/

section
variable (S)

/-- The integral of the orbit over `[0, t]`, as a bounded operator in `x`. -/
def integ (t : ℝ) : X →L[𝕜] X :=
  LinearMap.mkContinuous
    { toFun := fun x => ∫ s in (0 : ℝ)..t, orb S x s
      map_add' := fun x y => by
        rw [← intervalIntegral.integral_add ((orb_continuous S x).intervalIntegrable _ _)
          ((orb_continuous S y).intervalIntegrable _ _)]
        simp [orb]
      map_smul' := fun c x => by
        rw [RingHom.id_apply, ← intervalIntegral.integral_smul]; simp [orb] }
    |t| fun x => by
      simpa [mul_comm] using
        intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
          fun s _ => norm_orb S x s

lemma integ_apply (t : ℝ) (x : X) : integ S t x = ∫ s in (0 : ℝ)..t, orb S x s := rfl

lemma norm_integ_le {t : ℝ} (ht : 0 ≤ t) (x : X) : ‖integ S t x‖ ≤ t * ‖x‖ := by
  rw [integ_apply]
  simpa [mul_comm, abs_of_nonneg ht] using
    intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
      fun s _ => norm_orb S x s

/-- For `t ≥ 0` this is the integral of the orbit itself. -/
lemma integ_eq {t : ℝ} (ht : 0 ≤ t) (x : X) : integ S t x = ∫ s in (0 : ℝ)..t, S.T s x :=
  intervalIntegral.integral_congr fun s hs => by
    rw [uIcc_of_le ht] at hs; exact orb_of_nonneg S hs.1 x

lemma integ_deriv [CompleteSpace X] (t : ℝ) (x : X) :
    HasDerivAt (fun u => integ S u x) (orb S x t) t :=
  intervalIntegral.integral_hasDerivAt_right ((orb_continuous S x).intervalIntegrable _ _)
    ((orb_continuous S x).stronglyMeasurableAtFilter _ _) (orb_continuous S x).continuousAt

/-- `T h` moves the interval of integration. -/
lemma T_integ [CompleteSpace X] {h t : ℝ} (hh : 0 ≤ h) (ht : 0 ≤ t) (x : X) :
    S.T h (integ S t x) = integ S (t + h) x - integ S h x := by
  rw [integ_apply, integ_apply, integ_apply, ← ContinuousLinearMap.intervalIntegral_comp_comm _
    ((orb_continuous S x).intervalIntegrable _ _),
    intervalIntegral.integral_interval_sub_left ((orb_continuous S x).intervalIntegrable _ _)
    ((orb_continuous S x).intervalIntegrable _ _)]
  have := intervalIntegral.integral_comp_add_right (a := 0) (b := t) (orb S x) h
  rw [zero_add] at this
  rw [← this]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le ht] at hs
  rw [orb_of_nonneg S hs.1, orb_of_nonneg S (add_nonneg hs.1 hh), add_comm, S.add hh hs.1]

/-- A right derivative as a limit of difference quotients. -/
lemma tendsto_quot {f : ℝ → X} {f' : X} {t : ℝ} (h : HasDerivWithinAt f f' (Ioi t) t) :
    Tendsto (fun r : ℝ => r⁻¹ • (f (t + r) - f t)) (𝓝[>] 0) (𝓝 f') := by
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at h
  have h1 : Tendsto (fun r : ℝ => t + r) (𝓝[>] 0) (𝓝[>] t) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun r : ℝ => t + r := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr; simpa using hr
  refine (h.comp h1).congr fun r => ?_
  simp [slope_def_module]

/-- The averages lie in the domain: `A ∫₀ᵗ T s x ds = T t x - x`. -/
lemma hasGen_integ [CompleteSpace X] {t : ℝ} (ht : 0 ≤ t) (x : X) :
    HasGen S (integ S t x) (S.T t x - x) := by
  have h1 := tendsto_quot ((integ_deriv S t x).hasDerivWithinAt (s := Ioi t))
  have h2 := tendsto_quot ((integ_deriv S 0 x).hasDerivWithinAt (s := Ioi 0))
  rw [orb_of_nonneg S ht] at h1
  rw [orb_of_nonneg S le_rfl, T_zero] at h2
  refine (h1.sub h2).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have z : integ S 0 x = 0 := by simp [integ_apply]
  rw [T_integ S (le_of_lt hr) ht, ← smul_sub, z, zero_add]; congr 1; abel

lemma averages [CompleteSpace X] (x : X) :
    Tendsto (fun t : ℝ => t⁻¹ • integ S t x) (𝓝[>] 0) (𝓝 x) := by
  have h2 := tendsto_quot ((integ_deriv S 0 x).hasDerivWithinAt (s := Ioi 0))
  rw [orb_of_nonneg S le_rfl, T_zero] at h2
  simpa [integ_apply] using h2

lemma domain_dense [CompleteSpace X] : Dense ((generator S).domain : Set X) := fun x => by
  refine mem_closure_of_tendsto (averages S x) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have : HasGen S (t⁻¹ • integ S t x) (t⁻¹ • (S.T t x - x)) := by
    have := (hasGen_integ S (le_of_lt ht) x).smul ((t⁻¹ : ℝ) : 𝕜)
    simpa only [RCLike.real_smul_eq_coe_smul (K := 𝕜)] using this
  exact ⟨_, this⟩
end

/-- `T t x - x = ∫₀ᵗ T s (A x) ds` for `x` in the domain. -/
lemma sub_eq_integ [CompleteSpace X] {x y : X} (h : HasGen S x y) {t : ℝ} (ht : 0 ≤ t) :
    S.T t x - x = integ S t y := by
  rw [integ_eq S ht, ftc ht (f := fun s => S.T s x)
    (fun s hs => (orbit_deriv h hs.1).mono Icc_subset_Ici_self)
    ((orbit_continuousOn S y).mono Icc_subset_Ici_self), T_zero]

/-- The converse: divide by `t`. -/
lemma hasGen_of_integ [CompleteSpace X] {x y : X}
    (h : ∀ t : ℝ, 0 ≤ t → S.T t x - x = integ S t y) : HasGen S x y := by
  refine (averages S y).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [h t (le_of_lt ht)]

variable (S) in
lemma generator_closed [CompleteSpace X] : ClosedOp (generator S) := by
  intro u x y hx hy
  have : HasGen S x y := hasGen_of_integ fun t ht =>
    tendsto_nhds_unique ((((S.T t).continuous.tendsto x).comp hx).sub hx)
      ((((integ S t).continuous.tendsto y).comp hy).congr fun n =>
        (sub_eq_integ (generator_spec S (u n)) ht).symm)
  exact ⟨⟨y, this⟩, (generator_spec S _).unique this⟩

/-! ### Step 3: the resolvent -/

section
variable (S)

/-- The weighted orbit. -/
def wt (lam : ℝ) (x : X) (t : ℝ) : X := Real.exp (-(lam * t)) • orb S x t

lemma wt_continuous (lam : ℝ) (x : X) : Continuous (wt S lam x) :=
  (by fun_prop : Continuous fun t : ℝ => Real.exp (-(lam * t))).smul (orb_continuous S x)

lemma norm_wt (lam : ℝ) (x : X) (t : ℝ) : ‖wt S lam x t‖ ≤ Real.exp (-lam * t) * ‖x‖ := by
  rw [wt, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), neg_mul]
  gcongr; exact norm_orb S x t

variable {lam : ℝ}

lemma wt_integrable (hl : 0 < lam) (x : X) : IntegrableOn (wt S lam x) (Ioi 0) :=
  Integrable.mono' ((integrableOn_exp_mul_Ioi (neg_lt_zero.2 hl) 0).mul_const ‖x‖)
    (wt_continuous S lam x).aestronglyMeasurable
    (Eventually.of_forall fun t => norm_wt S lam x t)

lemma norm_wt_integral (hl : 0 < lam) (x : X) :
    ‖∫ t in Ioi (0 : ℝ), wt S lam x t‖ ≤ 1 / lam * ‖x‖ := by
  refine (norm_integral_le_of_norm_le
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.2 hl) 0).mul_const ‖x‖)
    (Eventually.of_forall fun t => norm_wt S lam x t)).trans (le_of_eq ?_)
  rw [integral_mul_const, integral_exp_mul_Ioi (neg_lt_zero.2 hl)]; simp

/-- `R lam x = ∫₀^∞ e^{-lam t} T t x dt`, a bounded operator for `lam > 0`. -/
def resolvent (lam : ℝ) (hl : 0 < lam) : X →L[𝕜] X :=
  LinearMap.mkContinuous
    { toFun := fun x => ∫ t in Ioi (0 : ℝ), wt S lam x t
      map_add' := fun x y => by
        rw [← integral_add (wt_integrable S hl x) (wt_integrable S hl y)]
        simp [wt, orb]
      map_smul' := fun c x => by
        rw [RingHom.id_apply, ← integral_smul]; simp [wt, orb, smul_comm c] }
    (1 / lam) (norm_wt_integral S hl)

lemma resolvent_apply (hl : 0 < lam) (x : X) :
    resolvent S lam hl x = ∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) • S.T t x :=
  setIntegral_congr_fun measurableSet_Ioi fun t ht => by
    simp only [wt, orb_of_nonneg S (le_of_lt ht)]

lemma norm_resolvent (hl : 0 < lam) : ‖resolvent S lam hl‖ ≤ 1 / lam :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- `T h R x = e^{lam h} (R x - ∫₀ʰ e^{-lam t} T t x dt)`. -/
lemma T_resolvent [CompleteSpace X] (hl : 0 < lam) {h : ℝ} (hh : 0 ≤ h) (x : X) :
    S.T h (resolvent S lam hl x) =
      Real.exp (lam * h) • (resolvent S lam hl x - ∫ t in (0 : ℝ)..h, wt S lam x t) := by
  have ii (a b : ℝ) := (wt_continuous S lam x).intervalIntegrable (μ := volume) a b
  have lim : Tendsto (fun N : ℝ => ∫ t in (0 : ℝ)..N, wt S lam x t) atTop
      (𝓝 (resolvent S lam hl x)) :=
    intervalIntegral_tendsto_integral_Ioi 0 (wt_integrable S hl x) tendsto_id
  refine tendsto_nhds_unique (((S.T h).continuous.tendsto _).comp lim) ?_
  refine (((lim.comp (tendsto_atTop_add_const_right _ h tendsto_id)).sub_const _).const_smul
    (Real.exp (lam * h))).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with N hN
  simp only [Function.comp, id]
  rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ (ii _ _),
    intervalIntegral.integral_interval_sub_left (ii _ _) (ii _ _),
    ← intervalIntegral.integral_smul]
  have := intervalIntegral.integral_comp_add_right (a := 0) (b := N)
    (fun t => Real.exp (lam * h) • wt S lam x t) h
  rw [zero_add] at this
  rw [← this]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le hN] at hs
  simp only [wt]
  rw [orb_of_nonneg S hs.1, orb_of_nonneg S (add_nonneg hs.1 hh), smul_smul, ← Real.exp_add,
    (S.T h).map_smul_of_tower, add_comm s h, S.add hh hs.1]
  congr 2; ring

/-- `R x ∈ D(A)` and `A R x = lam R x - x`. -/
lemma hasGen_resolvent [CompleteSpace X] (hl : 0 < lam) (x : X) :
    HasGen S (resolvent S lam hl x) (lam • resolvent S lam hl x - x) := by
  set R := resolvent S lam hl x
  have h1 : HasDerivAt (fun h : ℝ => Real.exp (lam * h) •
      (R - ∫ t in (0 : ℝ)..h, wt S lam x t)) (lam • R - x) 0 := by
    have a : HasDerivAt (fun h : ℝ => Real.exp (lam * h)) lam 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul lam).exp
    have b : HasDerivAt (fun h : ℝ => ∫ t in (0 : ℝ)..h, wt S lam x t) (wt S lam x 0) 0 :=
      intervalIntegral.integral_hasDerivAt_right ((wt_continuous S lam x).intervalIntegrable _ _)
        ((wt_continuous S lam x).stronglyMeasurableAtFilter _ _)
        (wt_continuous S lam x).continuousAt
    have c := a.smul (b.const_sub R)
    simp only [wt, orb_of_nonneg S le_rfl, T_zero, intervalIntegral.integral_same] at c
    have e : Real.exp (lam * 0) • -(Real.exp (-(lam * 0)) • x) + lam • (R - 0) = lam • R - x := by
      simp only [mul_zero, neg_zero, Real.exp_zero, one_smul, sub_zero]; abel
    rw [e] at c
    exact c
  refine (tendsto_quot (h1.hasDerivWithinAt (s := Ioi 0))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [T_resolvent S hl (le_of_lt hr)]; simp [R]

lemma T_resolvent_comm [CompleteSpace X] (hl : 0 < lam) {h : ℝ} (hh : 0 ≤ h) (x : X) :
    S.T h (resolvent S lam hl x) = resolvent S lam hl (S.T h x) := by
  change S.T h (∫ t in Ioi (0 : ℝ), wt S lam x t) = ∫ t in Ioi (0 : ℝ), wt S lam (S.T h x) t
  rw [← ContinuousLinearMap.integral_comp_comm _ (wt_integrable S hl x)]
  congr 1; ext t
  simp only [wt, orb]
  rw [(S.T h).map_smul_of_tower, T_comm S hh (le_max_right _ _)]

/-- `A R x = R A x` for `x ∈ D(A)`. -/
lemma resolvent_comm [CompleteSpace X] (hl : 0 < lam) {x y : X} (h : HasGen S x y) :
    HasGen S (resolvent S lam hl x) (resolvent S lam hl y) := by
  refine (((resolvent S lam hl).continuous.tendsto y).comp h).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  simp only [Function.comp]
  rw [(resolvent S lam hl).map_smul_of_tower, map_sub, T_resolvent_comm S hl (le_of_lt hr)]

lemma isResolvent [CompleteSpace X] (hl : 0 < lam) :
    IsResolvent (generator S) lam (resolvent S lam hl) := by
  refine ⟨fun x => ?_, fun x => ?_⟩
  · have h := hasGen_resolvent S hl x
    refine ⟨⟨_, h⟩, ?_⟩
    rw [(generator_spec S ⟨_, ⟨_, h⟩⟩).unique h]; abel
  · have h := generator_spec S x
    rw [map_sub, (resolvent S lam hl).map_smul_of_tower,
      (resolvent_comm S hl h).unique (hasGen_resolvent S hl x)]
    abel
end

/-! ### Step 4: uniqueness -/

/-- If the generator of `S` extends that of `S'`, then the semigroups agree. -/
lemma eq_of_le [CompleteSpace X] {S S' : ContractionSemigroup 𝕜 X}
    (h : ∀ x y, HasGen S' x y → HasGen S x y) {t : ℝ} (ht : 0 ≤ t) : S.T t = S'.T t := by
  have key (x y) (hx : HasGen S' x y) : S.T t x = S'.T t x := by
    have := ftc ht (f := fun s => S.T (t - s) (S'.T s x)) (f' := fun _ => 0)
      (fun s hs => by
        have := prod_deriv hs ((orbit_deriv hx hs.1).mono Icc_subset_Ici_self)
          (h _ _ (HasGen.map hx hs.1))
        rwa [sub_self] at this) continuousOn_const
    simp only [intervalIntegral.integral_zero, sub_self, sub_zero, T_zero] at this
    exact (sub_eq_zero.1 this.symm).symm
  refine ContinuousLinearMap.ext fun x => ?_
  exact congrFun ((S.T t).continuous.ext_on (domain_dense S') (S'.T t).continuous
    fun x hx => key x _ hx.choose_spec) x

lemma unique [CompleteSpace X] {S S' : ContractionSemigroup 𝕜 X}
    (h : generator S = generator S') {t : ℝ} (ht : 0 ≤ t) : S.T t = S'.T t :=
  eq_of_le (fun x y hx => by rwa [← mem_graph, h, mem_graph]) ht

/-- `ana.semigroups.semigroup.proof`, parts (a) to (d). -/
theorem semigroup [CompleteSpace X] (S : ContractionSemigroup 𝕜 X) :
    ((∀ x, ContinuousOn (fun t => S.T t x) (Ici 0)) ∧
      ∀ (x : (generator S).domain) (t : ℝ), 0 ≤ t →
        ∃ h : S.T t x ∈ (generator S).domain,
          HasDerivWithinAt (fun s => S.T s x) (generator S ⟨S.T t x, h⟩) (Ici 0) t ∧
          generator S ⟨S.T t x, h⟩ = S.T t (generator S x)) ∧
    (Dense ((generator S).domain : Set X) ∧ ClosedOp (generator S)) ∧
    (∀ lam : ℝ, 0 < lam →
      (Function.Bijective fun x : (generator S).domain => lam • (x : X) - generator S x) ∧
      ∃ R : X →L[𝕜] X, IsResolvent (generator S) lam R ∧ ‖R‖ ≤ 1 / lam ∧
        ∀ x, IntegrableOn (fun t : ℝ => Real.exp (-(lam * t)) • S.T t x) (Ioi 0) ∧
          R x = ∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) • S.T t x) ∧
    ∀ S' : ContractionSemigroup 𝕜 X, generator S' = generator S →
      ∀ t : ℝ, 0 ≤ t → S'.T t = S.T t := by
  refine ⟨⟨orbit_continuousOn S, fun x t ht => ?_⟩, ⟨domain_dense S, generator_closed S⟩,
    fun lam hl => ⟨(isResolvent S hl).bijective, resolvent S lam hl, isResolvent S hl,
      norm_resolvent S hl, fun x => ⟨?_, resolvent_apply S hl x⟩⟩,
    fun S' h t ht => unique h ht⟩
  · have h := HasGen.map (generator_spec S x) ht
    have e := (generator_spec S ⟨_, ⟨_, h⟩⟩).unique h
    exact ⟨⟨_, h⟩, by rw [e]; exact orbit_deriv (generator_spec S x) ht, e⟩
  · exact (wt_integrable S hl x).congr_fun
      (fun t ht => by simp only [wt, orb_of_nonneg S (le_of_lt ht)]) measurableSet_Ioi

end Arche.Lessons.OperatorSemigroups.Semigroup
