import Arche.Lessons.OperatorSemigroups.Basic
import Mathlib.Probability.Notation
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Tactic

/-! The space of the bounded uniformly continuous functions, and the operator that takes the mean of
a function over a random distance: a contraction, near the identity for small distances, with a
first order that depends only on two moments. Used for `ana.semigroups.heat.proof` and
`x.ana.semigroups.random-steps.solution`. -/

namespace Arche.Lessons.OperatorSemigroups.StepMean

open Filter Topology MeasureTheory Basic
open scoped BoundedContinuousFunction

section Space

variable (E : Type*) [NormedAddCommGroup E]

/-- The bounded uniformly continuous functions, a subspace of the bounded continuous ones. -/
def sub : Submodule ℝ (E →ᵇ ℝ) where
  carrier := {f | UniformContinuous f}
  zero_mem' := uniformContinuous_const
  add_mem' h k := UniformContinuous.add h k
  smul_mem' c _ h := UniformContinuous.const_smul h c

/-- The space `X` of the bounded uniformly continuous functions with the norm `sup |f|`. -/
def BUC : Type _ := ↥(sub E)

noncomputable instance : NormedAddCommGroup (BUC E) := inferInstanceAs (NormedAddCommGroup (sub E))

noncomputable instance : NormedSpace ℝ (BUC E) := inferInstanceAs (NormedSpace ℝ (sub E))

instance : CompleteSpace (BUC E) := by
  refine IsClosed.completeSpace_coe (s := (sub E : Set (E →ᵇ ℝ))) (hs := ?_)
  refine isClosed_of_closure_subset fun f hf => ?_
  rw [mem_closure_iff_seq_limit] at hf
  obtain ⟨u, hu, l⟩ := hf
  exact (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1 l).uniformContinuous
    (Frequently.of_forall hu)

variable {E}

instance : FunLike (BUC E) E ℝ where
  coe f := (Subtype.val (p := (· ∈ sub E)) f : E →ᵇ ℝ)
  coe_injective _ _ h := Subtype.ext (DFunLike.coe_injective h)

lemma uniform (f : BUC E) : UniformContinuous f := Subtype.property (p := (· ∈ sub E)) f

@[fun_prop] lemma cont (f : BUC E) : Continuous f := (uniform f).continuous

lemma add_apply (f g : BUC E) (x : E) : (f + g) x = f x + g x := rfl
lemma sub_apply (f g : BUC E) (x : E) : (f - g) x = f x - g x := rfl
lemma smul_apply (c : ℝ) (f : BUC E) (x : E) : (c • f) x = c * f x := rfl

lemma le_norm (f : BUC E) (x : E) : |f x| ≤ ‖f‖ := BoundedContinuousFunction.norm_coe_le_norm (Subtype.val (p := (· ∈ sub E)) f) x

lemma norm_le' {f : BUC E} {c : ℝ} (hc : 0 ≤ c) (h : ∀ x, |f x| ≤ c) : ‖f‖ ≤ c :=
  (BoundedContinuousFunction.norm_le hc).2 h

lemma sum_apply {ι : Type*} (s : Finset ι) (g : ι → BUC E) (x : E) :
    (∑ i ∈ s, g i) x = ∑ i ∈ s, g i x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, add_apply, ih]

/-- A bounded and uniformly continuous function as an element of `X`. -/
noncomputable def mk (f : E → ℝ) (hu : UniformContinuous f) (hb : ∃ M, ∀ x, |f x| ≤ M) : BUC E :=
  ⟨BoundedContinuousFunction.ofNormedAddCommGroup f hu.continuous hb.choose hb.choose_spec, hu⟩

lemma mk_apply (f : E → ℝ) (hu : UniformContinuous f) (hb : ∃ M, ∀ x, |f x| ≤ M) (x : E) :
    mk f hu hb x = f x := rfl

/-- The modulus of continuity: `|f y - f x| ≤ ε` if `‖y - x‖ ≤ δ`. -/
lemma modulus (f : BUC E) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y : E, ‖y - x‖ ≤ δ → |f y - f x| ≤ ε := by
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.1 (uniform f) ε hε
  refine ⟨δ / 2, by positivity, fun x y hxy => ?_⟩
  have := @h y x (by rw [dist_eq_norm]; linarith)
  exact this.le

end Space

section Step

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] (ν : Measure E) [IsProbabilityMeasure ν]

set_option linter.unusedSectionVars false

lemma step_integrable (f : BUC E) (r : ℝ) (x : E) :
    Integrable (fun z => f (x + r • z)) ν :=
  Integrable.of_bound (by fun_prop) ‖f‖ (Eventually.of_forall fun z => le_norm f _)

lemma step_bound (f : BUC E) (r : ℝ) (x : E) : |∫ z, f (x + r • z) ∂ν| ≤ ‖f‖ := by
  have := norm_integral_le_of_norm_le_const (μ := ν)
    (f := fun z => f (x + r • z)) (C := ‖f‖)
    (Eventually.of_forall fun z => le_norm f (x + r • z))
  simpa using this

lemma step_uniform (f : BUC E) (r : ℝ) :
    UniformContinuous fun x => ∫ z, f (x + r • z) ∂ν := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := modulus f (half_pos hε)
  refine ⟨δ, hδ, fun {x y} hxy => ?_⟩
  rw [dist_eq_norm] at hxy ⊢
  rw [← integral_sub (step_integrable ν f r x) (step_integrable ν f r y)]
  have := norm_integral_le_of_norm_le_const (μ := ν)
    (f := fun z => f (x + r • z) - f (y + r • z)) (C := ε / 2)
    (Eventually.of_forall fun z => h (y + r • z) (x + r • z) (by
      rw [add_sub_add_right_eq_sub]; exact hxy.le))
  simp only [probReal_univ, mul_one] at this
  linarith

/-- `x ↦ E f(x + r Z)` as an element of `X`. -/
noncomputable def mean (r : ℝ) (f : BUC E) : BUC E :=
  mk (fun x => ∫ z, f (x + r • z) ∂ν) (step_uniform ν f r) ⟨‖f‖, step_bound ν f r⟩

/-- The mean of `f` at the random point `x + r Z`, where `Z` has the distribution `ν`:
a contraction of the space `X`. -/
noncomputable def step (r : ℝ) : BUC E →L[ℝ] BUC E :=
  LinearMap.mkContinuous
    { toFun := mean ν r
      map_add' := fun f g => DFunLike.ext _ _ (fun x =>
        integral_add (step_integrable ν f r x) (step_integrable ν g r x))
      map_smul' := fun c f => DFunLike.ext _ _ (fun x =>
        integral_const_mul c _) } 1
    fun f => by rw [one_mul]; exact norm_le' (norm_nonneg _) (step_bound ν f r)

lemma step_apply (r : ℝ) (f : BUC E) (x : E) :
    step ν r f x = ∫ z, f (x + r • z) ∂ν := rfl

lemma step_norm (r : ℝ) : ‖step ν r‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _

lemma step_zero : step ν 0 = 1 := by
  refine ContinuousLinearMap.ext fun f => DFunLike.ext _ _ (fun x => ?_)
  rw [step_apply]
  simp

/-- The part of an integrable weight on which `r ‖z‖ > δ` tends to `0` for `r → 0`. -/
lemma tail {W : E → ℝ} (hW : Integrable W ν) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun r : ℝ => ∫ z, W z * (if r * ‖z‖ ≤ δ then 0 else 1) ∂ν) (𝓝[>] 0) (𝓝 0) := by
  have m (r : ℝ) : Measurable fun z : E => if r * ‖z‖ ≤ δ then (0 : ℝ) else 1 :=
    Measurable.ite (measurableSet_le (by fun_prop) measurable_const) measurable_const
      measurable_const
  have := tendsto_integral_filter_of_dominated_convergence (μ := ν) (l := 𝓝[>] (0 : ℝ))
    (F := fun r z => W z * (if r * ‖z‖ ≤ δ then 0 else 1)) (f := fun _ => 0) (fun z => |W z|)
    (Eventually.of_forall fun r => hW.aestronglyMeasurable.mul (m r).aestronglyMeasurable)
    (Eventually.of_forall fun r => Eventually.of_forall fun z => by
      split_ifs <;> simp) hW.abs
    (Eventually.of_forall fun z => by
      have l : Tendsto (fun r : ℝ => r * ‖z‖) (𝓝[>] 0) (𝓝 0) := by
        have : Continuous fun r : ℝ => r * ‖z‖ := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [l.eventually_le_const hδ] with r hr
      simp [hr])
  simpa using this

/-- `|E f(x + rZ) - f(x)| ≤ ε + 2 sup|f| P(r|Z| > δ)`, so the mean tends to `f` uniformly. -/
lemma step_cont (f : BUC E) : Tendsto (fun r => step ν r f) (𝓝[>] 0) (𝓝 f) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := modulus f (half_pos hε)
  have l := ((tail ν (integrable_const (2 * ‖f‖)) hδ).const_add (ε / 2))
  rw [add_zero] at l
  filter_upwards [l.eventually_lt_const (half_lt_self hε), self_mem_nhdsWithin] with r hr hr0
  rw [dist_eq_norm]
  have i : Integrable (fun z : E => 2 * ‖f‖ * (if r * ‖z‖ ≤ δ then (0 : ℝ) else 1)) ν :=
    Integrable.of_bound ((measurable_const.mul (Measurable.ite
      (measurableSet_le (by fun_prop) measurable_const) measurable_const
      measurable_const)).aestronglyMeasurable) (2 * ‖f‖) (Eventually.of_forall fun z => by
        have := norm_nonneg f
        split_ifs <;> simp)
  refine lt_of_le_of_lt (norm_le' (add_nonneg (half_pos hε).le (integral_nonneg fun z => by
    have := norm_nonneg f
    dsimp; split_ifs <;> positivity)) fun x => ?_) hr
  change |(∫ z, f (x + r • z) ∂ν) - f x| ≤ _
  have e : (∫ z, f (x + r • z) ∂ν) - f x = ∫ z, (f (x + r • z) - f x) ∂ν := by
    rw [integral_sub (step_integrable ν f r x) (integrable_const _)]; simp
  have e' : ε / 2 + ∫ z, 2 * ‖f‖ * (if r * ‖z‖ ≤ δ then (0 : ℝ) else 1) ∂ν =
      ∫ z, (ε / 2 + 2 * ‖f‖ * (if r * ‖z‖ ≤ δ then (0 : ℝ) else 1)) ∂ν := by
    rw [integral_add (integrable_const _) i]; simp
  rw [e, e', ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (g := fun z => ε / 2 + 2 * ‖f‖ *
    (if r * ‖z‖ ≤ δ then (0 : ℝ) else 1)) ((integrable_const _).add i) (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs]
  split_ifs with c
  · rw [mul_zero, add_zero]
    refine h _ _ ?_
    rwa [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (le_of_lt hr0)]
  · have := abs_sub (f (x + r • z)) (f x)
    linarith [le_norm f (x + r • z), le_norm f x]

/-- The first order of a small step. Suppose that `f (x + h) = f x + a x h + b x h / 2 + r x h`,
where `a x` is homogeneous of degree one with the mean `0`, `b x` is homogeneous of degree two
with the mean `g x`, and `r x h` is small of the second order, uniformly in `x`. Then
`(E f(x + √(2t) Z) - f x) / t → g x` uniformly in `x`. -/
theorem first_order (f g : BUC E) (a b : E → E → ℝ)
    (ha : ∀ x (r : ℝ) h, a x (r • h) = r * a x h)
    (hb : ∀ x (r : ℝ) h, b x (r • h) = r ^ 2 * b x h)
    (ia : ∀ x, Integrable (a x) ν) (ib : ∀ x, Integrable (b x) ν)
    (ma : ∀ x, ∫ z, a x z ∂ν = 0) (mb : ∀ x, ∫ z, b x z ∂ν = g x)
    (sq : Integrable (fun z : E => ‖z‖ ^ 2) ν) {M : ℝ} (hM : 0 ≤ M)
    (rem : ∀ ε > 0, ∃ δ > 0, ∀ x h, |f (x + h) - f x - a x h - b x h / 2| ≤
      ‖h‖ ^ 2 * (ε + M * (if ‖h‖ ≤ δ then 0 else 1))) :
    Tendsto (fun t : ℝ => t⁻¹ • (step ν √(2 * t) f - f)) (𝓝[>] 0) (𝓝 g) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set m := ∫ z, ‖z‖ ^ 2 ∂ν
  have hm : 0 ≤ m := integral_nonneg fun z => by positivity
  obtain ⟨δ, hδ, h⟩ := rem (ε / (4 * (m + 1))) (by positivity)
  have s : Tendsto (fun t : ℝ => √(2 * t)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun t : ℝ => √(2 * t) := by fun_prop
      simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have : (0 : ℝ) < t := ht
      exact Set.mem_Ioi.2 (by positivity)
  have l := ((tail ν sq hδ).comp s).const_mul (2 * M)
  rw [mul_zero] at l
  filter_upwards [l.eventually_lt_const (half_pos hε), self_mem_nhdsWithin] with t hr ht
  have ht : 0 < t := ht
  set r := √(2 * t)
  have hr0 : 0 < r := by positivity
  have r2 : r ^ 2 = 2 * t := Real.sq_sqrt (by positivity)
  simp only [Function.comp] at hr
  rw [dist_eq_norm]
  let W : E → ℝ := fun z => ‖z‖ ^ 2 * (if r * ‖z‖ ≤ δ then 0 else 1)
  have iW : Integrable W ν := by
    refine sq.mono' (sq.aestronglyMeasurable.mul (Measurable.ite
      (measurableSet_le (by fun_prop) measurable_const) measurable_const
      measurable_const).aestronglyMeasurable) (Eventually.of_forall fun z => ?_)
    simp only [W]
    split_ifs <;> simp
  have small : ‖t⁻¹ • (step ν r f - f) - g‖ ≤
      2 * (ε / (4 * (m + 1))) * m + 2 * M * ∫ z, W z ∂ν := by
    refine norm_le' ?_ fun x => ?_
    · have : 0 ≤ ∫ z, W z ∂ν := integral_nonneg fun z => by
        simp only [W, Pi.zero_apply]; split_ifs <;> positivity
      positivity
    change |t⁻¹ * ((∫ z, f (x + r • z) ∂ν) - f x) - g x| ≤ _
    have e : t⁻¹ * ((∫ z, f (x + r • z) ∂ν) - f x) - g x =
        ∫ z, t⁻¹ * (f (x + r • z) - f x - a x (r • z) - b x (r • z) / 2) ∂ν := by
      have i1 := step_integrable ν f r x
      have i2 := (ia x).const_mul r
      have i3 := ((ib x).const_mul (r ^ 2)).div_const 2
      simp only [ha, hb]
      have j1 : Integrable (fun z => f (x + r • z) - f x) ν := i1.sub (integrable_const _)
      have j2 : Integrable (fun z => f (x + r • z) - f x - r * a x z) ν := j1.sub i2
      rw [integral_const_mul, integral_sub j2 i3, integral_sub j1 i2,
        integral_sub i1 (integrable_const _), integral_const_mul, integral_div, integral_const_mul, ma, mb, r2]
      simp
      field_simp
    have e' : 2 * (ε / (4 * (m + 1))) * m + 2 * M * ∫ z, W z ∂ν =
        ∫ z, (2 * (ε / (4 * (m + 1))) * ‖z‖ ^ 2 + 2 * M * W z) ∂ν := by
      rw [integral_add (sq.const_mul _) (iW.const_mul _), integral_const_mul, integral_const_mul]
    rw [e, e', ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (g := fun z => 2 * (ε / (4 * (m + 1))) * ‖z‖ ^ 2 +
      2 * M * W z) ((sq.const_mul _).add (iW.const_mul _))
      (Eventually.of_forall fun z => ?_)
    rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ t⁻¹), Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (h x (r • z)) (by positivity)).trans (le_of_eq ?_)
    rw [norm_smul, Real.norm_of_nonneg hr0.le, mul_pow, r2]
    simp only [W]
    field_simp
  have q : 2 * (ε / (4 * (m + 1))) * m ≤ ε / 2 := by
    have : 2 * (ε / (4 * (m + 1))) * m = ε / 2 * (m / (m + 1)) := by field_simp; ring
    rw [this]
    have : m / (m + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    nlinarith
  linarith

end Step

end Arche.Lessons.OperatorSemigroups.StepMean
