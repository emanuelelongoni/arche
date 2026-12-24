import Arche.Lessons.Brownian.Reflection
import Arche.Lessons.Brownian.Rotation
import Arche.Lessons.Brownian.SphereUnique

/-! Brownian motion leaves a ball around its start at a uniformly distributed point: Step 1 of
`prob.brownian.dirichlet.proof`. -/

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace Arche.Lessons.Brownian.SphereExit
open StoppingTimes Restart PathSpace Rotation SphereUnique Arche.Lessons.Brownian.Vector
open Arche.Lessons.Pde.MeanValue (E S σ surface)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} {B : ℝ≥0 → Ω → Fin n → ℝ}

/-- The first time depends only on the set of times at which the path is in the set. -/
theorem first_congr {F G : Type*} {S : Set F} {T : Set G} {f : ℝ≥0 → F} {g : ℝ≥0 → G}
    (h : ∀ t, f t ∈ S ↔ g t ∈ T) (q : ℝ≥0) : first S q f = first T q g :=
  eq_of_forall_gt_iff fun x => by simp only [first_lt_iff, h]

/-- The first time with `|w| = r`. -/
noncomputable def exitTime (r : ℝ) (w : ℝ≥0 → E n) : ℝ≥0∞ := first (sphere 0 r) 0 w

/-- The place at this time. -/
noncomputable def exitPt (r : ℝ) (w : ℝ≥0 → E n) : E n := w (exitTime r w).toNNReal

theorem exitTime_eq (r : ℝ) (w : ℝ≥0 → E n) :
    exitTime r w = first {p : ℝ × E n | ‖p.2‖ = p.1} 0 fun t => (r, w t) :=
  first_congr (fun t => by simp) 0

theorem measurable_exitPt : Measurable fun p : ℝ × Paths (E n) => exitPt p.1 p.2.1 := by
  simp only [exitPt, exitTime_eq]
  exact measurable_place (isClosed_eq (continuous_norm.comp continuous_snd) continuous_fst)

theorem measurable_scaled (r : ℝ) : Measurable fun w : Paths (E n) => r⁻¹ • exitPt r w.1 :=
  (measurable_exitPt.comp (measurable_prodMk_left (x := r))).const_smul r⁻¹

/-- A rotation does not change the time. -/
theorem exitTime_rotate (L : E n ≃ₗᵢ[ℝ] E n) (r : ℝ) (w : ℝ≥0 → E n) :
    exitTime r (fun t => L (w t)) = exitTime r w :=
  first_congr (fun t => by simp) 0

/-- Almost surely the path leaves each ball, since its first coordinate takes all values. -/
theorem unbounded (h : IsBrownianIn B P) (hc : ∀ ω, Continuous fun t => B t ω) (hn : 0 < n) :
    ∀ᵐ ω ∂P, ∀ M : ℝ, ∃ t, M < ‖pt B t ω‖ := by
  filter_upwards [Reflection.reaches_all (h.coord ⟨0, hn⟩)
    fun ω => (continuous_apply _).comp (hc ω)] with ω hω M
  obtain ⟨t, ht⟩ := hω (|M| + 1)
  refine ⟨t, (lt_of_le_of_lt (le_abs_self M) (lt_add_one _)).trans_le ?_⟩
  have := PiLp.norm_apply_le (pt B t ω) ⟨0, hn⟩
  rw [pt, PiLp.toLp_apply, ht, Real.norm_eq_abs] at this
  exact (le_abs_self _).trans this

/-- A continuous path that starts in `0` and gets out of the ball meets the sphere. -/
theorem exitTime_lt {w : ℝ≥0 → E n} (hw : Continuous w) (h0 : w 0 = 0) {r : ℝ} (hr : 0 ≤ r) {t : ℝ≥0}
    (ht : r ≤ ‖w t‖) : exitTime r w ≤ t ∧ ‖exitPt r w‖ = r := by
  obtain ⟨s, -, h1, h2⟩ := Reflection.exists_eq hw.norm (zero_le : 0 ≤ t) (by simpa [h0]) ht
  have h3 : exitTime r w ≤ s := first_le zero_le (by simpa using h2)
  refine ⟨h3.trans (by exact_mod_cast h1), ?_⟩
  exact mem_sphere_zero_iff_norm.1 (first_mem isClosed_sphere hw (h3.trans_lt ENNReal.coe_lt_top)).2

/-- Step 1: `B_σ / r` is uniformly distributed on the unit sphere, where `σ` is the first time with
`|B_σ| = r`. -/
theorem uniform_exit (h : IsBrownianIn B P) (hc : ∀ ω, Continuous fun t => B t ω) (hn : 0 < n)
    {r : ℝ} (hr : 0 < r) :
    P.map (fun ω => r⁻¹ • exitPt r fun t => pt B t ω) = uniform n := by
  have := h.isProbabilityMeasure
  have := isProbabilityMeasure_uniform hn
  let c := continuous_pt hc
  have mG : Measurable fun w : Paths (E n) => r⁻¹ • exitPt r w.1 := measurable_scaled r
  have mX := measurable_toPaths (measurable_pt h) c
  have mV : Measurable fun ω => r⁻¹ • exitPt r fun t => pt B t ω := mG.comp mX
  have := (Measure.isProbabilityMeasure_map_iff mV.aemeasurable (μ := P)).2 inferInstance
  refine unique ?_ uniform_sphere (fun L => ?_) uniform_rotate
  · refine (ae_map_iff mV.aemeasurable
      (isClosed_eq continuous_norm continuous_const).measurableSet).2 ?_
    filter_upwards [unbounded h hc hn] with ω hω
    obtain ⟨t, ht⟩ := hω r
    simp only [norm_smul, (exitTime_lt (c ω) (by simp [pt, h.zero]) hr.le ht.le).2]
    rw [norm_inv, Real.norm_of_nonneg hr.le, inv_mul_cancel₀ hr.ne']
  · -- `L(B)` is a Brownian motion with the same `σ`
    have cL (ω : Ω) : Continuous fun t => L (pt B t ω) := L.continuous.comp (c ω)
    have mL (t : ℝ≥0) : Measurable fun ω => L (pt B t ω) :=
      L.continuous.measurable.comp (measurable_pt h t)
    have e := congrArg (Measure.map fun w : Paths (E n) => r⁻¹ • exitPt r w.1)
      (map_toPaths_eq mL cL (measurable_pt h) c (law_rotate h L))
    rw [Measure.map_map mG (measurable_toPaths mL cL), Measure.map_map mG mX] at e
    rw [Measure.map_map L.continuous.measurable mV]
    refine Eq.trans ?_ e
    congr 1
    ext1 ω
    simp only [Function.comp, map_smul, toPaths, exitPt, exitTime_rotate]

/-- The mean value of a function at the place where the path leaves a ball with the centre `z` is
the mean value over the sphere. -/
theorem mean_exit (h : IsBrownianIn B P) (hc : ∀ ω, Continuous fun t => B t ω) (hn : 0 < n)
    {r : ℝ} (hr : 0 < r) {v : E n → ℝ} (cv : Continuous v) (z : E n) :
    ∫ ω, v (z + exitPt r fun t => pt B t ω) ∂P =
      ((σ n).real univ)⁻¹ * surface (fun y => v (z + y)) r := by
  have mV : Measurable fun ω => r⁻¹ • exitPt r fun t => pt B t ω :=
    (measurable_scaled r).comp (measurable_toPaths (measurable_pt h) (continuous_pt hc))
  have cf : Continuous fun y : E n => v (z + r • y) := by fun_prop
  have e : ∫ y, v (z + r • y) ∂uniform n = ∫ ω, v (z + exitPt r fun t => pt B t ω) ∂P := by
    rw [← uniform_exit h hc hn hr, integral_map mV.aemeasurable cf.aestronglyMeasurable]
    simp only [smul_inv_smul₀ hr.ne']
  rw [← e, uniform, integral_map measurable_subtypeVal.aemeasurable cf.aestronglyMeasurable,
    integral_smul_measure, ENNReal.toReal_inv]
  rfl

end Arche.Lessons.Brownian.SphereExit
