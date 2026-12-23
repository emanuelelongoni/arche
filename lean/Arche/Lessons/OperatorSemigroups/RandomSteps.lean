import Arche.Lessons.OperatorSemigroups.Chernoff
import Arche.Lessons.OperatorSemigroups.Heat
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.IdentDistrib
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

/-! The central limit theorem for bounded uniformly continuous functions, from Chernoff's product
formula and the heat semigroup. The central limit theorem of Mathlib is not used. -/

namespace Arche.Lessons.OperatorSemigroups.RandomSteps

open Filter Topology MeasureTheory ProbabilityTheory Basic StepMean Heat Set
open scoped RealInnerProductSpace

/-! ### Step 1: the first order -/

/-- `D`: the functions `f ∈ X` with `f', f'' ∈ X`. -/
def smooth : Submodule ℝ (BUC ℝ) where
  carrier := {f | ∃ p q : BUC ℝ, (∀ x, HasDerivAt f (p x) x) ∧ ∀ x, HasDerivAt p (q x) x}
  zero_mem' := ⟨0, 0, fun x => hasDerivAt_const x 0, fun x => hasDerivAt_const x 0⟩
  add_mem' := by
    rintro f g ⟨p, q, h, k⟩ ⟨p', q', h', k'⟩
    exact ⟨p + p', q + q', fun x => (h x).add (h' x), fun x => (k x).add (k' x)⟩
  smul_mem' := by
    rintro c f ⟨p, q, h, k⟩
    exact ⟨c • p, c • q, fun x => (h x).const_mul c, fun x => (k x).const_mul c⟩

/-- The basis of `ℝ` with the single vector `1`. -/
noncomputable def unit : OrthonormalBasis (Fin 1) ℝ ℝ := OrthonormalBasis.singleton (Fin 1) ℝ

lemma unit_apply (i : Fin 1) : unit i = 1 := OrthonormalBasis.singleton_apply _

lemma toLine {g : ℝ → ℝ} {g' x : ℝ} (h : HasDerivAt g g' x) (i : Fin 1) :
    HasLineDerivAt ℝ g g' x (unit i) := by
  rw [unit_apply]
  simpa using h.hasFDerivAt.hasLineDerivAt (1 : ℝ)

/-- `A f = f''` for the generator `A` of the heat semigroup on `ℝ`. -/
lemma heat_gen {f p q : BUC ℝ} (hp : ∀ x, HasDerivAt f (p x) x)
    (hq : ∀ x, HasDerivAt p (q x) x) : HasGen (heat ℝ) f q := by
  simpa using generator_heat unit f (fun _ => p) (fun _ _ => q) (fun i x => toLine (hp x) i)
    (fun i _ x => toLine (hq x) i)

/-- `(F(t) f - f) / t → f''`: only `E(X) = 0` and `E(X²) = 1` are used. -/
lemma step_gen (ν : Measure ℝ) [IsProbabilityMeasure ν] (i1 : Integrable (fun z => z) ν)
    (i2 : Integrable (fun z => z ^ 2) ν) (m1 : ∫ z, z ∂ν = 0) (m2 : ∫ z, z ^ 2 ∂ν = 1)
    {f p q : BUC ℝ} (hp : ∀ x, HasDerivAt f (p x) x) (hq : ∀ x, HasDerivAt p (q x) x) :
    Tendsto (fun t : ℝ => t⁻¹ • (step ν √(2 * t) f - f)) (𝓝[>] 0) (𝓝 q) := by
  refine first_order ν f q (fun x h => h * p x) (fun x h => h ^ 2 * q x)
    (fun x r h => by simp only [smul_eq_mul]; ring) (fun x r h => by simp only [smul_eq_mul]; ring)
    (fun x => i1.mul_const _) (fun x => i2.mul_const _)
    (fun x => by rw [integral_mul_const, m1, zero_mul])
    (fun x => by rw [integral_mul_const, m2, one_mul]) (by simpa using i2)
    (M := 2 * ‖q‖) (by positivity) fun ε hε => ?_
  obtain ⟨δ, hδ, h⟩ := remainder unit f (fun _ => p) (fun _ _ => q)
    (fun i x => toLine (hp x) i) (fun i _ x => toLine (hq x) i) hε
  refine ⟨δ, hδ, fun x k => ?_⟩
  have := h x k
  simp only [Finset.univ_unique, Finset.sum_singleton, unit_apply] at this
  have e (k : ℝ) : ⟪(1 : ℝ), k⟫ = k := by simp
  rw [e] at this
  refine le_of_eq_of_le ?_ this
  congr 1; ring

/-- The exponential distribution, the weight `e^{-s} ds` on `s > 0`. -/
noncomputable def expo : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity fun s => ENNReal.ofReal (Real.exp (-s))

instance : IsProbabilityMeasure expo := by
  refine ⟨?_⟩
  rw [expo, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi 0)
      (Eventually.of_forall fun s => (Real.exp_pos _).le), integral_exp_neg_Ioi_zero,
    ENNReal.ofReal_one]

lemma expo_integral (u : ℝ → ℝ) : ∫ s, u s ∂expo = ∫ s in Ioi (0 : ℝ), Real.exp (-s) * u s := by
  rw [expo, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]

/-- The integral over `y > x`: `∫ e^{-(y-x)} g(y) dy`. -/
noncomputable def above (g : BUC ℝ) : BUC ℝ := step expo 1 g

/-- The integral over `y < x`: `∫ e^{-(x-y)} g(y) dy`. -/
noncomputable def below (g : BUC ℝ) : BUC ℝ := step expo (-1) g

lemma above_eq (g : BUC ℝ) (x : ℝ) : above g x = ∫ y in Ioi x, Real.exp (-(y - x)) * g y := by
  rw [above, step_apply, expo_integral]
  have := (measurePreserving_add_left volume x).setIntegral_preimage_emb
    (measurableEmbedding_addLeft x) (fun y => Real.exp (-(y - x)) * g y) (Ioi x)
  rw [← this]
  simp

lemma below_eq (g : BUC ℝ) (x : ℝ) : below g x = ∫ y in Iio x, Real.exp (-(x - y)) * g y := by
  rw [below, step_apply, expo_integral]
  have := (Measure.measurePreserving_sub_left volume x).setIntegral_preimage_emb
    (Homeomorph.subLeft x).measurableEmbedding (fun y => Real.exp (-(x - y)) * g y) (Iio x)
  have e : (fun t => x - t) ⁻¹' Iio x = Ioi 0 := by ext s; simp
  rw [← this, e]
  simp [sub_eq_add_neg]

/-- The derivative of the integral over `y > x`. -/
lemma above_deriv (g : ℝ → ℝ) (hg : Continuous g) {M : ℝ} (hM : ∀ x, |g x| ≤ M) (x : ℝ) :
    HasDerivAt (fun x => ∫ s in Ioi (0 : ℝ), Real.exp (-s) * g (x + s))
      ((∫ s in Ioi (0 : ℝ), Real.exp (-s) * g (x + s)) - g x) x := by
  let k (y : ℝ) : ℝ := Real.exp (-y) * g y
  have kc : Continuous k := by fun_prop
  have ki (a : ℝ) : IntegrableOn k (Ioi a) :=
    ((integrableOn_exp_neg_Ioi a).mul_const M).mono' kc.aestronglyMeasurable
      (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left (hM y) (Real.exp_pos _).le)
  have e (x : ℝ) : (∫ s in Ioi (0 : ℝ), Real.exp (-s) * g (x + s)) =
      Real.exp x * ((∫ y in Ioi (0 : ℝ), k y) - ∫ y in (0 : ℝ)..x, k y) := by
    have h1 := (measurePreserving_add_left volume x).setIntegral_preimage_emb
      (measurableEmbedding_addLeft x) k (Ioi x)
    rw [← intervalIntegral.integral_interval_add_Ioi (ki 0) (ki x), add_sub_cancel_left, ← h1,
      ← integral_const_mul]
    have : (fun s => x + s) ⁻¹' Ioi x = Ioi 0 := by ext s; simp
    rw [this]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp only [k]
    rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  have d : HasDerivAt (fun x => ∫ y in (0 : ℝ)..x, k y) (k x) x :=
    intervalIntegral.integral_hasDerivAt_right (kc.intervalIntegrable _ _)
      (kc.stronglyMeasurableAtFilter _ _) kc.continuousAt
  have := (Real.hasDerivAt_exp x).mul (d.const_sub (∫ y in Ioi (0 : ℝ), k y))
  refine (this.congr_of_eventuallyEq (Eventually.of_forall e)).congr_deriv ?_
  rw [e x]
  simp only [k]
  have : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  linear_combination (-g x) * this

lemma above_hasDeriv (g : BUC ℝ) (x : ℝ) : HasDerivAt (above g) (above g x - g x) x := by
  have h := above_deriv g (cont g) (le_norm g) x
  have e (x : ℝ) : above g x = ∫ s in Ioi (0 : ℝ), Real.exp (-s) * g (x + s) := by
    rw [above, step_apply, expo_integral]; simp
  rw [e]
  exact h.congr_of_eventuallyEq (Eventually.of_forall e)

lemma below_hasDeriv (g : BUC ℝ) (x : ℝ) : HasDerivAt (below g) (g x - below g x) x := by
  have h := above_deriv (fun y => g (-y)) ((cont g).comp continuous_neg)
    (fun y => le_norm g (-y)) (-x)
  have e (x : ℝ) : below g x = ∫ s in Ioi (0 : ℝ), Real.exp (-s) * g (-(-x + s)) := by
    rw [below, step_apply, expo_integral]; simp [add_comm]
  have := h.scomp x (hasDerivAt_neg x)
  rw [← e, neg_neg] at this
  refine (this.congr_of_eventuallyEq (Eventually.of_forall e)).congr_deriv ?_
  simp

/-- `{f - f'' : f ∈ D} = X`: for `g ∈ X` take `f(x) = ½ ∫ e^{-|x-y|} g(y) dy`; then
`f'(x) = ½ ∫ sgn(y - x) e^{-|x-y|} g(y) dy` and `f'' = f - g`. -/
lemma onto (g : BUC ℝ) : ∃ f p : BUC ℝ, (∀ x, HasDerivAt f (p x) x) ∧
    (∀ x, HasDerivAt p ((f - g) x) x) ∧
    (∀ x, f x = (1 / 2) * ((∫ y in Iio x, Real.exp (-(x - y)) * g y) +
      ∫ y in Ioi x, Real.exp (-(y - x)) * g y)) := by
  refine ⟨(1 / 2 : ℝ) • (below g + above g), (1 / 2 : ℝ) • (above g - below g),
    fun x => ?_, fun x => ?_, fun x => ?_⟩
  · refine (((below_hasDeriv g x).add (above_hasDeriv g x)).const_mul (1 / 2)).congr_deriv ?_
    simp only [StepMean.smul_apply, StepMean.sub_apply]; ring
  · refine (((above_hasDeriv g x).sub (below_hasDeriv g x)).const_mul (1 / 2)).congr_deriv ?_
    simp only [StepMean.smul_apply, StepMean.sub_apply, StepMean.add_apply]; ring
  · rw [← below_eq, ← above_eq]; rfl

/-! ### Step 2: many steps -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- As the variables are independent, `n` steps give `E f(x + r (X₁ + ⋯ + Xₙ))`. -/
lemma many_steps {X : ℕ → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) P) (ind : iIndepFun X P)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (law : ∀ i, P.map (X i) = ν) (r : ℝ) (n : ℕ)
    (f : BUC ℝ) (x : ℝ) :
    (step ν r ^ n) f x = ∫ ω, f (x + r * ∑ i ∈ Finset.range n, X i ω) ∂P := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    change (step ν r ^ n) (step ν r f) x = _
    rw [ih]
    let S : Ω → ℝ := ∑ i ∈ Finset.range n, X i
    have hS : AEMeasurable S P := Finset.aemeasurable_sum _ fun i _ => hX i
    have iS : IndepFun S (X n) P := ind.indepFun_sum_range_succ₀ hX n
    have pS : IsProbabilityMeasure (P.map S) :=
      (Measure.isProbabilityMeasure_map_iff hS).2 inferInstance
    have c := iS.map_add_eq_map_conv_map₀ hS (hX n)
    rw [law] at c
    have l : ∫ ω, f (x + r * ∑ i ∈ Finset.range (n + 1), X i ω) ∂P =
        ∫ w, f (x + r * w) ∂(P.map (S + X n)) := by
      rw [integral_map (hS.add (hX n)) (by fun_prop)]
      simp [Finset.sum_range_succ, S]
    rw [l, c, integral_conv, integral_map hS]
    · simp only [S, Finset.sum_apply, step_apply, smul_eq_mul, mul_add, add_assoc]
    · refine Continuous.aestronglyMeasurable ?_
      have := (cont (step ν r f)).comp (by fun_prop : Continuous fun s : ℝ => x + r * s)
      simpa [Function.comp_def, step_apply, mul_add, add_assoc] using this
    · exact Integrable.of_bound (by fun_prop) ‖f‖ (Eventually.of_forall fun z => le_norm f _)

/-- The means `E f(x + √(2t) (X₁ + ⋯ + Xₙ)/√n)` tend to `(T(t) f)(x)`, where `T` is the heat
semigroup on `ℝ`. -/
theorem to_heat {X : ℕ → Ω → ℝ} (ind : iIndepFun X P) (id : ∀ i, IdentDistrib (X i) (X 0) P P)
    (m1 : ∫ ω, X 0 ω ∂P = 0) (m2 : ∫ ω, X 0 ω ^ 2 ∂P = 1) (f : BUC ℝ) (x : ℝ) {t : ℝ}
    (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ => ∫ ω, f (x + √(2 * t) * ((∑ i ∈ Finset.range n, X i ω) / √n)) ∂P)
      atTop (𝓝 ((heat ℝ).T t f x)) := by
  have hX (i : ℕ) : AEMeasurable (X i) P := (id i).aemeasurable_fst
  let ν := P.map (X 0)
  have pν : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff (hX 0)).2 inferInstance
  have sq : Integrable (fun ω => X 0 ω ^ 2) P := by
    by_contra h; rw [integral_undef h] at m2; exact zero_ne_one m2
  have i1 : Integrable (X 0) P :=
    ((memLp_two_iff_integrable_sq (hX 0).aestronglyMeasurable).2 sq).integrable one_le_two
  have D : smooth ≤ (generator (heat ℝ)).domain := fun g ⟨p, q, h, k⟩ => ⟨q, heat_gen h k⟩
  have key := Chernoff.chernoff (heat ℝ) smooth D ?_ (fun t => step ν √(2 * t))
    (fun t _ => step_norm ν _) (by simp [step_zero]) ?_ f ht
  · have ev : Tendsto (fun g : BUC ℝ => g x) (𝓝 ((heat ℝ).T t f)) (𝓝 ((heat ℝ).T t f x)) := by
      refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
        (fun g => le_norm (g - (heat ℝ).T t f) x)
        (tendsto_iff_norm_sub_tendsto_zero.1 tendsto_id))
    refine (ev.comp key).congr fun n => ?_
    simp only [Function.comp]
    rw [many_steps hX ind ν (fun i => (id i).map_eq)]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    dsimp only
    congr 2
    rw [← mul_div_assoc, Real.sqrt_div (by positivity)]
    ring
  · refine dense_univ.mono fun g _ => ?_
    obtain ⟨f, p, h, k, -⟩ := onto g
    refine ⟨f, ⟨p, f - g, h, k⟩, ?_⟩
    rw [(generator_spec (heat ℝ) ⟨f, D ⟨p, f - g, h, k⟩⟩).unique (heat_gen h k)]
    abel
  · rintro g ⟨p, q, h, k⟩
    rw [(generator_spec (heat ℝ) ⟨g, D ⟨p, q, h, k⟩⟩).unique (heat_gen h k)]
    refine step_gen ν ?_ ?_ ?_ ?_ h k
    · exact (integrable_map_measure aestronglyMeasurable_id (hX 0)).2 i1
    · exact (integrable_map_measure (by fun_prop) (hX 0)).2 sq
    · rw [integral_map (hX 0) (by fun_prop)]; exact m1
    · rw [integral_map (hX 0) (by fun_prop)]; exact m2

/-- `x.ana.semigroups.random-steps.solution`. For independent variables with the same
distribution, mean `0` and variance `1`, and a bounded uniformly continuous `f`,
`E f((X₁ + ⋯ + Xₙ)/√n) → (2π)^{-1/2} ∫ f(y) e^{-y²/2} dy`. -/
theorem random_steps {X : ℕ → Ω → ℝ} (ind : iIndepFun X P)
    (id : ∀ i, IdentDistrib (X i) (X 0) P P) (m1 : ∫ ω, X 0 ω ∂P = 0)
    (m2 : ∫ ω, X 0 ω ^ 2 ∂P = 1) {f : ℝ → ℝ} (hb : ∃ M, ∀ x, |f x| ≤ M)
    (hf : UniformContinuous f) :
    Tendsto (fun n : ℕ => ∫ ω, f ((∑ i ∈ Finset.range n, X i ω) / √n) ∂P) atTop
      (𝓝 (1 / √(2 * Real.pi) * ∫ y, f y * Real.exp (-y ^ 2 / 2))) := by
  have h := to_heat ind id m1 m2 (mk f hf hb) 0 (t := 1 / 2) (by norm_num)
  have e : (heat ℝ).T (1 / 2) (mk f hf hb) 0 =
      1 / √(2 * Real.pi) * ∫ y, f y * Real.exp (-y ^ 2 / 2) := by
    change heatOp ℝ (1 / 2) (mk f hf hb) 0 = _
    rw [heatOp_kernel (by norm_num), ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [kernel, Module.finrank_self, mk_apply, zero_sub, norm_neg, Real.norm_eq_abs, sq_abs]
    have a : (4 * Real.pi * (1 / 2)) ^ (-((1 : ℕ) : ℝ) / 2) = 1 / √(2 * Real.pi) := by
      rw [show 4 * Real.pi * (1 / 2) = 2 * Real.pi by ring, Real.sqrt_eq_rpow, Nat.cast_one,
        neg_div, Real.rpow_neg (by positivity), one_div, one_div]
    rw [a]
    norm_num
    ring
  rw [e] at h
  simpa [mk_apply] using h

end Arche.Lessons.OperatorSemigroups.RandomSteps
