import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Tactic

/-! The space `H¹₀(Ω)` of a plane open set, as the closure of the test functions. -/

noncomputable section
namespace Arche.Lessons.GeoPlane.Shared
open MeasureTheory Filter Set Metric
open scoped Topology ContDiff Convolution NNReal ENNReal RealInnerProductSpace

abbrev E := EuclideanSpace ℝ (Fin 2)
/-- `L²(Ω)`. -/
abbrev L2 (Ω : Set E) := Lp ℝ 2 (volume.restrict Ω)
/-- The square integrable vector fields on `Ω`. -/
abbrev G2 (Ω : Set E) := Lp E 2 (volume.restrict Ω)

/-- The smooth functions with compact support in `Ω`. -/
structure Test (Ω : Set E) (φ : E → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  compact : HasCompactSupport φ
  inside : tsupport φ ⊆ Ω

lemma gradient_add' {f g : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    gradient (fun y => f y + g y) x = gradient f x + gradient g x := by
  simp only [gradient]; rw [fderiv_fun_add hf hg, map_add]

lemma gradient_smul' {f : E → ℝ} {x : E} (c : ℝ) (hf : DifferentiableAt ℝ f x) :
    gradient (fun y => c * f y) x = c • gradient f x := by
  simp only [gradient]; rw [fderiv_const_mul hf, map_smul]

/-- The pairs `(φ, ∇φ)` of the test functions. -/
def tests (Ω : Set E) : Submodule ℝ (L2 Ω × G2 Ω) where
  carrier := {p | ∃ φ, Test Ω φ ∧ p.1 =ᵐ[volume.restrict Ω] φ ∧
    p.2 =ᵐ[volume.restrict Ω] gradient φ}
  zero_mem' := by
    refine ⟨fun _ => 0, ⟨contDiff_const, HasCompactSupport.zero, by simp [tsupport]⟩,
      Lp.coeFn_zero _ _ _, ?_⟩
    filter_upwards [Lp.coeFn_zero E 2 (volume.restrict Ω)] with x hx
    simpa [gradient] using hx
  add_mem' := by
    rintro p q ⟨φ, h, a, b⟩ ⟨ψ, k, c, d⟩
    have dφ := h.smooth.differentiable (by simp)
    have dψ := k.smooth.differentiable (by simp)
    refine ⟨fun x => φ x + ψ x, ⟨h.smooth.add k.smooth, h.compact.add k.compact,
      (tsupport_add φ ψ).trans (union_subset h.inside k.inside)⟩, ?_, ?_⟩
    · filter_upwards [Lp.coeFn_add p.1 q.1, a, c] with x e a c
      exact e.trans (congrArg₂ (· + ·) a c)
    · filter_upwards [Lp.coeFn_add p.2 q.2, b, d] with x e a c
      rw [gradient_add' (dφ x) (dψ x)]; exact e.trans (congrArg₂ (· + ·) a c)
  smul_mem' := by
    rintro r p ⟨φ, h, a, b⟩
    have dφ := h.smooth.differentiable (by simp)
    refine ⟨fun x => r * φ x, ⟨contDiff_const.mul h.smooth, h.compact.mul_left,
      (tsupport_mul_subset_right).trans h.inside⟩, ?_, ?_⟩
    · filter_upwards [Lp.coeFn_smul r p.1, a] with x e a
      exact e.trans (congrArg (r * ·) a)
    · filter_upwards [Lp.coeFn_smul r p.2, b] with x e a
      rw [gradient_smul' r (dφ x)]; exact e.trans (congrArg (r • ·) a)

/-- `H¹₀(Ω)`, the closure of the test functions for the norms of `u` and `∇u` in `L²`. An
element is the pair `(u, ∇u)`. -/
def H (Ω : Set E) : Submodule ℝ (L2 Ω × G2 Ω) := (tests Ω).topologicalClosure

/-- `f` belongs to `H¹₀(Ω)` and has the gradient `g`. -/
def Rep (Ω : Set E) (f : E → ℝ) (g : E → E) : Prop :=
  ∃ p ∈ H Ω, p.1 =ᵐ[volume.restrict Ω] f ∧ p.2 =ᵐ[volume.restrict Ω] g

lemma Test.memLp {Ω : Set E} {φ : E → ℝ} (h : Test Ω φ) (s : Set E) :
    MemLp φ 2 (volume.restrict s) :=
  (h.smooth.continuous.memLp_of_hasCompactSupport h.compact).restrict s

lemma Test.cont_gradient {Ω : Set E} {φ : E → ℝ} (h : Test Ω φ) : Continuous (gradient φ) :=
  (InnerProductSpace.toDual ℝ E).symm.continuous.comp (h.smooth.continuous_fderiv (by simp))

lemma Test.compact_gradient {Ω : Set E} {φ : E → ℝ} (h : Test Ω φ) :
    HasCompactSupport (gradient φ) :=
  (h.compact.fderiv ℝ).comp_left (g := (InnerProductSpace.toDual ℝ E).symm) (map_zero _)

lemma Test.memLp_gradient {Ω : Set E} {φ : E → ℝ} (h : Test Ω φ) (s : Set E) :
    MemLp (gradient φ) 2 (volume.restrict s) :=
  (h.cont_gradient.memLp_of_hasCompactSupport h.compact_gradient).restrict s

lemma Test.rep {Ω : Set E} {φ : E → ℝ} (h : Test Ω φ) : Rep Ω φ (gradient φ) :=
  ⟨((h.memLp Ω).toLp φ, (h.memLp_gradient Ω).toLp _),
    subset_closure ⟨φ, h, (h.memLp Ω).coeFn_toLp, (h.memLp_gradient Ω).coeFn_toLp⟩,
    (h.memLp Ω).coeFn_toLp, (h.memLp_gradient Ω).coeFn_toLp⟩

/-- Bounded convergence in `L²` of a set of finite measure. -/
lemma lim_L2 {F : Type*} [NormedAddCommGroup F] {μ : Measure E} [IsFiniteMeasure μ]
    {u : ℕ → Lp F 2 μ} {w : ℕ → E → F} {v : E → F} (hu : ∀ n, u n =ᵐ[μ] w n)
    (hv : AEStronglyMeasurable v μ) {C : ℝ} (hw : ∀ n x, ‖w n x‖ ≤ C)
    (lim : ∀ᵐ x ∂μ, Tendsto (fun n => w n x) atTop (𝓝 (v x))) :
    ∃ m : MemLp v 2 μ, Tendsto u atTop (𝓝 (m.toLp v)) := by
  have bv : ∀ᵐ x ∂μ, ‖v x‖ ≤ C := by
    filter_upwards [lim] with x h
    exact le_of_tendsto h.norm (Eventually.of_forall fun n => hw n x)
  have m : MemLp v 2 μ := MemLp.of_bound hv C bv
  refine ⟨m, ?_⟩
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm]
  have e : ∀ n, eLpNorm (⇑(u n) - v) 2 μ = (∫⁻ x, ‖w n x - v x‖ₑ^(2:ℝ) ∂μ)^(1/(2:ℝ)) := by
    intro n
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      ((Lp.aestronglyMeasurable _).sub hv)]
    norm_num
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [hu n] with x h
    simp [h]
  simp_rw [e]
  have z : Tendsto (fun n => ∫⁻ x, ‖w n x - v x‖ₑ^(2:ℝ) ∂μ) atTop (𝓝 (∫⁻ _, 0 ∂μ)) := by
    refine tendsto_lintegral_of_dominated_convergence' (fun _ => ENNReal.ofReal (C+C)^(2:ℝ))
      (fun n => ?_) (fun n => ?_) ?_ ?_
    · exact (((Lp.aestronglyMeasurable (u n)).congr (hu n)).sub hv).eNorm.pow_const _
    · filter_upwards [bv] with x h
      refine ENNReal.rpow_le_rpow ?_ (by norm_num)
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans (add_le_add (hw n x) h))
    · simp only [lintegral_const]
      exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (by simp))
        (measure_ne_top _ _)
    · filter_upwards [lim] with x h
      have := (tendsto_iff_norm_sub_tendsto_zero.mp h)
      have := (ENNReal.tendsto_ofReal this)
      simp only [ofReal_norm, ENNReal.ofReal_zero] at this
      simpa [Function.comp_def] using
        (ENNReal.continuous_rpow_const (y := 2)).tendsto 0 |>.comp this
  simpa [Function.comp_def] using
    (ENNReal.continuous_rpow_const (y := 1/(2:ℝ))).tendsto _ |>.comp z

/-- A bounded limit of functions of `H¹₀(Ω)` belongs to it, if the gradients converge too. -/
lemma Rep.lim {Ω : Set E} (hΩ : volume Ω ≠ ⊤) {f : ℕ → E → ℝ} {g : ℕ → E → E} {f' : E → ℝ}
    {g' : E → E} (h : ∀ n, Rep Ω (f n) (g n)) {C : ℝ} (hf : ∀ n x, ‖f n x‖ ≤ C)
    (hg : ∀ n x, ‖g n x‖ ≤ C) (mf : AEStronglyMeasurable f' (volume.restrict Ω))
    (mg : AEStronglyMeasurable g' (volume.restrict Ω))
    (lf : ∀ᵐ x ∂volume.restrict Ω, Tendsto (fun n => f n x) atTop (𝓝 (f' x)))
    (lg : ∀ᵐ x ∂volume.restrict Ω, Tendsto (fun n => g n x) atTop (𝓝 (g' x))) :
    Rep Ω f' g' := by
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hΩ.lt_top⟩
  choose p hp a b using h
  obtain ⟨m, l⟩ := lim_L2 a mf hf lf
  obtain ⟨m', l'⟩ := lim_L2 b mg hg lg
  exact ⟨(m.toLp f', m'.toLp g'), (tests Ω).isClosed_topologicalClosure.mem_of_tendsto
    (l.prodMk_nhds l') (Eventually.of_forall hp), m.coeFn_toLp, m'.coeFn_toLp⟩

end Arche.Lessons.GeoPlane.Shared
