import Arche.Lessons.Statistics.Defs
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.Integration

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
open Arche.Lessons.Statistics.Defs
noncomputable section
namespace Arche.Lessons.Statistics.CramerRao

variable {X : Type*} [MeasurableSpace X]

/-- The derivative `p'_θ(x)` in the parameter. -/
def dp (p : ℝ → X → ℝ) (θ : ℝ) (x : X) : ℝ := deriv (fun t => p t x) θ

/-- The hypotheses of the theorem on the open interval `Θ`, with (1), (2) and (3). -/
structure Smooth (μ : Measure X) (Θ : Set ℝ) (P : ℝ → Measure X) (p : ℝ → X → ℝ)
    (S : X → ℝ) : Prop where
  isOpen : IsOpen Θ
  interval : OrdConnected Θ
  prob : ∀ θ ∈ Θ, IsProbabilityMeasure (P θ)
  density : ∀ θ ∈ Θ, HasDensity μ (P θ) (p θ)
  /-- (1) -/
  support : ∀ θ ∈ Θ, ∀ θ' ∈ Θ, {x | 0 < p θ x} = {x | 0 < p θ' x}
  /-- (2) -/
  diff : ∀ x, ∀ θ ∈ Θ, DifferentiableAt ℝ (fun t => p t x) θ
  /-- (3) -/
  bound : ∀ θ₀ ∈ Θ, ∃ U ⊆ Θ, IsOpen U ∧ OrdConnected U ∧ θ₀ ∈ U ∧ ∃ H : X → ℝ, Measurable H ∧
    (∀ x, 0 ≤ H x) ∧ (∀ θ ∈ U, ∀ x, |dp p θ x| ≤ H x) ∧ Integrable (fun x => (1 + |S x|) * H x) μ

open Classical in
/-- The score. -/
def score (p : ℝ → X → ℝ) (θ : ℝ) (x : X) : ℝ := if 0 < p θ x then dp p θ x / p θ x else 0

/-- The information, a number in `[0,∞]`. -/
def info (P : ℝ → Measure X) (p : ℝ → X → ℝ) (θ : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (score p θ x ^ 2) ∂P θ

variable {μ : Measure X} {Θ : Set ℝ} {P : ℝ → Measure X} {p : ℝ → X → ℝ} {S : X → ℝ} {θ : ℝ}

/-- Step 1: the derivative is measurable, as a limit of quotients. -/
lemma measurable_dp (h : Smooth μ Θ P p S) (hθ : θ ∈ Θ) : Measurable (dp p θ) := by
  classical
  refine measurable_of_tendsto_metrizable' (𝓝[≠] θ)
    (f := fun t x => if t ∈ Θ then slope (fun s => p s x) θ t else 0) (fun t => ?_) ?_
  · by_cases ht : t ∈ Θ
    · simp only [ht, ite_true, slope_def_field]
      exact ((h.density t ht).measurable.sub (h.density θ hθ).measurable).div_const _
    · simp only [ht, ite_false]; exact measurable_const
  · rw [tendsto_pi_nhds]
    intro x
    refine ((hasDerivAt_iff_tendsto_slope.1 (h.diff x θ hθ).hasDerivAt)).congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (h.isOpen.mem_nhds hθ)] with t ht
    simp [ht]

/-- Step 1: differentiation under the integral sign for a weight `w`. -/
lemma under (h : Smooth μ Θ P p S) (hθ : θ ∈ Θ) {w : X → ℝ} (hw : Measurable w)
    (hb : ∀ x, |w x| ≤ 1 + |S x|) (hi : ∀ t ∈ Θ, Integrable (fun x => w x * p t x) μ) :
    HasDerivAt (fun t => ∫ x, w x * p t x ∂μ) (∫ x, w x * dp p θ x ∂μ) θ := by
  obtain ⟨U, hU, oU, cU, hθU, H, -, H0, hH, iH⟩ := h.bound θ hθ
  rw [hasDerivAt_iff_tendsto_slope]
  have near : ∀ᶠ t in 𝓝[≠] θ, t ∈ U ∧ t ≠ θ :=
    Eventually.and (mem_nhdsWithin_of_mem_nhds (oU.mem_nhds hθU)) eventually_mem_nhdsWithin
  have key : Tendsto (fun t => ∫ x, w x * slope (fun s => p s x) θ t ∂μ) (𝓝[≠] θ)
      (𝓝 (∫ x, w x * dp p θ x ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => (1 + |S x|) * H x) ?_ ?_ iH ?_
    · filter_upwards [near] with t ht
      simp only [slope_def_field]
      exact (hw.mul (((h.density t (hU ht.1)).measurable.sub
        (h.density θ hθ).measurable).div_const _)).aestronglyMeasurable
    · filter_upwards [near] with t ht
      refine .of_forall fun x => ?_
      -- the mean value theorem
      have mv := cU.convex.norm_image_sub_le_of_norm_deriv_le (f := fun s => p s x)
        (fun s hs => h.diff x s (hU hs)) (fun s hs => hH s hs x) hθU ht.1
      have : 0 < |t - θ| := abs_pos.2 (sub_ne_zero.2 ht.2)
      rw [Real.norm_eq_abs, abs_mul, slope_def_field, abs_div]
      refine mul_le_mul (hb x) ((div_le_iff₀ this).2 mv) (by positivity) (by positivity)
    · exact .of_forall fun x =>
        (hasDerivAt_iff_tendsto_slope.1 (h.diff x θ hθ).hasDerivAt).const_mul (w x)
  refine key.congr' ?_
  filter_upwards [near] with t ht
  rw [slope_def_field, ← integral_sub (hi t (hU ht.1)) (hi θ hθ), ← integral_div]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [slope_def_field]; ring

/-- Where the density vanishes, its derivative vanishes, so `p' = ℓ p` everywhere. -/
lemma dp_eq (h : Smooth μ Θ P p S) (hθ : θ ∈ Θ) (x : X) : dp p θ x = score p θ x * p θ x := by
  unfold score
  split_ifs with hx
  · field_simp
  · have z : (fun t => p t x) =ᶠ[𝓝 θ] fun _ => 0 := by
      filter_upwards [h.isOpen.mem_nhds hθ] with t ht
      have : ¬ 0 < p t x := fun hp =>
        hx ((Set.ext_iff.1 (h.support t ht θ hθ) x).1 hp)
      exact le_antisymm (not_lt.1 this) ((h.density t ht).nonneg x)
    rw [dp, z.deriv_eq]; simp

lemma measurable_score (h : Smooth μ Θ P p S) (hθ : θ ∈ Θ) : Measurable (score p θ) := by
  classical
  exact Measurable.ite (measurableSet_lt measurable_const (h.density θ hθ).measurable)
    ((measurable_dp h hθ).div (h.density θ hθ).measurable) measurable_const

/-- Step 1: the score has the mean zero. -/
lemma score_mean (h : Smooth μ Θ P p S) (hθ : θ ∈ Θ) : ∫ x, score p θ x ∂P θ = 0 := by
  have d := under h hθ (w := fun _ => 1) measurable_const (fun x => by simp) (fun t ht => by
    have := h.prob t ht
    simpa using (h.density t ht).integrable)
  have c : (fun t => ∫ x, (1 : ℝ) * p t x ∂μ) =ᶠ[𝓝 θ] fun _ => 1 := by
    filter_upwards [h.isOpen.mem_nhds hθ] with t ht
    have := h.prob t ht
    simpa using (h.density t ht).integral_one
  have := d.unique ((hasDerivAt_const θ (1 : ℝ)).congr_of_eventuallyEq c)
  rw [(h.density θ hθ).integral_eq]
  simpa [dp_eq h hθ] using this

variable (hS : Measurable S) (hS2 : ∀ θ ∈ Θ, Integrable (fun x => S x ^ 2) (P θ))
include hS hS2

lemma memS (hθ : θ ∈ Θ) : MemLp S 2 (P θ) :=
  (memLp_two_iff_integrable_sq hS.aestronglyMeasurable).2 (hS2 θ hθ)

/-- Step 1: `m'(θ) = E_θ(S ℓ_θ)`. -/
lemma mean_deriv (h : Smooth μ Θ P p S) (hθ : θ ∈ Θ) :
    HasDerivAt (fun t => ∫ x, S x ∂P t) (∫ x, S x * score p θ x ∂P θ) θ := by
  have d := under h hθ hS (fun x => by linarith [abs_nonneg (S x)]) (fun t ht => by
    have := h.prob t ht
    exact (h.density t ht).integrable_iff.1 ((memS hS hS2 ht).integrable (by norm_num)))
  have e : ∫ x, S x * score p θ x ∂P θ = ∫ x, S x * dp p θ x ∂μ := by
    rw [(h.density θ hθ).integral_eq]
    simp_rw [dp_eq h hθ, mul_assoc]
  rw [e]
  refine d.congr_of_eventuallyEq ?_
  filter_upwards [h.isOpen.mem_nhds hθ] with t ht
  exact (h.density t ht).integral_eq S

omit hS hS2 in
lemma memScore (h : Smooth μ Θ P p S) (hθ : θ ∈ Θ) (hI : info P p θ < ∞) :
    MemLp (score p θ) 2 (P θ) ∧ info P p θ = ENNReal.ofReal (∫ x, score p θ x ^ 2 ∂P θ) := by
  have m := measurable_score h hθ
  have i : Integrable (fun x => score p θ x ^ 2) (P θ) :=
    ⟨(m.pow_const 2).aestronglyMeasurable, by
      rwa [hasFiniteIntegral_iff_ofReal (.of_forall fun x => sq_nonneg _)]⟩
  exact ⟨(memLp_two_iff_integrable_sq m.aestronglyMeasurable).2 i,
    (ofReal_integral_eq_lintegral_ofReal i (.of_forall fun x => sq_nonneg _)).symm⟩

omit hS hS2 in
/-- The inequality of Cauchy and Schwarz. -/
lemma cauchySchwarz {Q : Measure X} {f g : X → ℝ} (hf : MemLp f 2 Q) (hg : MemLp g 2 Q) :
    (∫ x, f x * g x ∂Q) ^ 2 ≤ (∫ x, f x ^ 2 ∂Q) * ∫ x, g x ^ 2 ∂Q := by
  have a := hf.integrable_sq
  have b : Integrable (fun x => f x * g x) Q := hf.integrable_mul hg
  have c := hg.integrable_sq
  have := discrim_le_zero (a := ∫ x, f x ^ 2 ∂Q) (b := 2 * ∫ x, f x * g x ∂Q)
    (c := ∫ x, g x ^ 2 ∂Q) fun t => by
      have n : 0 ≤ ∫ x, (t * f x + g x) ^ 2 ∂Q := integral_nonneg fun x => sq_nonneg _
      have e : ∀ x, (t * f x + g x) ^ 2 = t ^ 2 * f x ^ 2 + 2 * t * (f x * g x) + g x ^ 2 :=
        fun x => by ring
      simp_rw [e] at n
      rw [integral_add ((a.const_mul _).fun_add (b.const_mul _)) c,
        integral_add (a.const_mul _) (b.const_mul _), integral_const_mul, integral_const_mul] at n
      linarith
  rw [discrim] at this
  linarith

/-- The derivative as a covariance: `m'(θ) = E_θ((S - m(θ)) ℓ_θ)`. -/
lemma covariance (h : Smooth μ Θ P p S) (hθ : θ ∈ Θ) (hI : info P p θ < ∞) :
    deriv (fun t => ∫ x, S x ∂P t) θ =
      ∫ x, (S x - ∫ y, S y ∂P θ) * score p θ x ∂P θ := by
  have := h.prob θ hθ
  have ml := (memScore h hθ hI).1
  have i : Integrable (fun x => S x * score p θ x) (P θ) := (memS hS hS2 hθ).integrable_mul ml
  simp_rw [sub_mul]
  rw [integral_sub i ((ml.integrable (by norm_num)).const_mul _), integral_const_mul,
    score_mean h hθ, mul_zero, sub_zero, (mean_deriv hS hS2 h hθ).deriv]

omit hS2 in
lemma var_eq (h : Smooth μ Θ P p S) (hθ : θ ∈ Θ) :
    Var[S; P θ] = ∫ x, (S x - ∫ y, S y ∂P θ) ^ 2 ∂P θ := by
  have := h.prob θ hθ
  exact variance_eq_integral hS.aemeasurable

/-- Step 2: the inequality of part (a). -/
lemma inequality (h : Smooth μ Θ P p S) (hθ : θ ∈ Θ) (h0 : 0 < info P p θ) (hI : info P p θ < ∞) :
    deriv (fun t => ∫ x, S x ∂P t) θ ^ 2 / (info P p θ).toReal ≤ Var[S; P θ] := by
  have := h.prob θ hθ
  obtain ⟨ml, e⟩ := memScore h hθ hI
  have cs := cauchySchwarz ((memS hS hS2 hθ).sub (memLp_const (∫ y, S y ∂P θ))) ml
  simp only [Pi.sub_apply] at cs
  rw [← covariance hS hS2 h hθ hI, ← var_eq hS h hθ] at cs
  rw [div_le_iff₀ (ENNReal.toReal_pos h0.ne' hI.ne), e,
    ENNReal.toReal_ofReal (integral_nonneg fun x => sq_nonneg _)]
  exact cs

/-- Step 2: the case of equality, part (b). -/
lemma equality (h : Smooth μ Θ P p S) (hθ : θ ∈ Θ) (h0 : 0 < info P p θ) (hI : info P p θ < ∞) :
    Var[S; P θ] = deriv (fun t => ∫ x, S x ∂P t) θ ^ 2 / (info P p θ).toReal ↔
      ∃ c : ℝ, ∀ᵐ x ∂P θ, S x - ∫ y, S y ∂P θ = c * score p θ x := by
  have := h.prob θ hθ
  obtain ⟨ml, e⟩ := memScore h hθ hI
  have I0 := ENNReal.toReal_pos h0.ne' hI.ne
  have eI : ∫ x, score p θ x ^ 2 ∂P θ = (info P p θ).toReal := by
    rw [e, ENNReal.toReal_ofReal (integral_nonneg fun x => sq_nonneg _)]
  have cov := covariance hS hS2 h hθ hI
  set I := (info P p θ).toReal
  set m := ∫ y, S y ∂P θ
  set d := deriv (fun t => ∫ x, S x ∂P t) θ
  have mS : MemLp (fun x => S x - m) 2 (P θ) := (memS hS hS2 hθ).sub (memLp_const m)
  have i1 : Integrable (fun x => (S x - m) ^ 2) (P θ) := mS.integrable_sq
  have i2 : Integrable (fun x => (S x - m) * score p θ x) (P θ) := mS.integrable_mul ml
  have i3 := ml.integrable_sq
  -- the square of `S - m - cℓ`
  have sq (c : ℝ) : ∫ x, (S x - m - c * score p θ x) ^ 2 ∂P θ =
      Var[S; P θ] - 2 * c * d + c ^ 2 * I := by
    have ex : ∀ x, (S x - m - c * score p θ x) ^ 2 =
      (S x - m) ^ 2 - 2 * c * ((S x - m) * score p θ x) + c ^ 2 * score p θ x ^ 2 := fun x => by ring
    simp_rw [ex]
    rw [integral_add (show Integrable (fun x => (S x - m) ^ 2 - 2 * c * ((S x - m) * score p θ x)) (P θ)
        from i1.sub (i2.const_mul _)) (i3.const_mul _),
      integral_sub i1 (i2.const_mul _), integral_const_mul, integral_const_mul, ← cov, eI,
      ← var_eq hS h hθ]
  constructor
  · intro hv
    refine ⟨d / I, ?_⟩
    have z : ∫ x, (S x - m - d / I * score p θ x) ^ 2 ∂P θ = 0 := by
      rw [sq, hv]; field_simp; ring
    have i4 : Integrable (fun x => (S x - m - d / I * score p θ x) ^ 2) (P θ) :=
      (mS.sub (ml.const_mul (d / I))).integrable_sq
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) i4).1 z] with x hx
    exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 hx)
  · rintro ⟨c, hc⟩
    have v : Var[S; P θ] = c ^ 2 * I := by
      rw [var_eq hS h hθ, ← eI, ← integral_const_mul]
      refine integral_congr_ae (hc.mono fun x hx => ?_)
      simp only; rw [hx]; ring
    have d' : d = c * I := by
      rw [cov, ← eI, ← integral_const_mul]
      refine integral_congr_ae (hc.mono fun x hx => ?_)
      simp only; rw [hx]; ring
    rw [v, d']; field_simp

omit hS hS2

/-- The product densities. -/
def prodDensity (p : ℝ → X → ℝ) (n : ℕ) (θ : ℝ) (x : Fin n → X) : ℝ := ∏ i, p θ (x i)

/-- Step 3: where all densities are positive, the score of the list is the sum of the scores. -/
lemma score_prod (h : Smooth μ Θ P p S) (hθ : θ ∈ Θ) {n : ℕ} (x : Fin n → X)
    (hx : ∀ i, 0 < p θ (x i)) : score (prodDensity p n) θ x = ∑ i, score p θ (x i) := by
  have pos : 0 < prodDensity p n θ x := Finset.prod_pos fun i _ => hx i
  have := logDeriv_fun_prod (s := (Finset.univ : Finset (Fin n))) (f := fun i t => p t (x i)) (x := θ)
    (fun i _ => (hx i).ne') (fun i _ => h.diff (x i) θ hθ)
  simp only [logDeriv_apply] at this
  rw [score, ite_eq_left pos]
  refine Eq.trans this (Finset.sum_congr rfl fun i _ => ?_)
  rw [score, ite_eq_left (hx i)]; rfl

/-- Step 3: this happens almost surely. -/
lemma score_prod_ae (h : Smooth μ Θ P p S) (hθ : θ ∈ Θ) (n : ℕ) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin n => P θ),
      score (prodDensity p n) θ x = ∑ i, score p θ (x i) := by
  have := h.prob θ hθ
  have a : ∀ᵐ x ∂(Measure.pi fun _ : Fin n => P θ), ∀ i, 0 < p θ (x i) :=
    ae_all_iff.2 fun i => (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => P θ) i).ae
      (h.density θ hθ).ae_pos
  exact a.mono fun x hx => score_prod h hθ x hx

/-- Step 3: the products of two different scores have the mean zero, and the squares add up. -/
lemma info_prod (h : Smooth μ Θ P p S) (hθ : θ ∈ Θ) (hI : info P p θ < ∞) (n : ℕ) :
    info (fun t => Measure.pi fun _ : Fin n => P t) (prodDensity p n) θ = n * info P p θ := by
  have := h.prob θ hθ
  obtain ⟨ml, e⟩ := memScore h hθ hI
  let Q := Measure.pi fun _ : Fin n => P θ
  have mi (i : Fin n) : MemLp (fun x : Fin n → X => score p θ (x i)) 2 Q :=
    ml.comp_measurePreserving (measurePreserving_eval _ i)
  have ii (i j : Fin n) : Integrable (fun x : Fin n → X => score p θ (x i) * score p θ (x j)) Q :=
    (mi i).integrable_mul (mi j)
  have ev (i j : Fin n) : ∫ x, score p θ (x i) * score p θ (x j) ∂Q =
      if i = j then ∫ x, score p θ x ^ 2 ∂P θ else 0 := by
    split_ifs with hij
    · subst hij
      simp_rw [← sq]
      exact integral_comp_eval (μ := fun _ : Fin n => P θ) (f := fun x => score p θ x ^ 2)
        ml.integrable_sq.aestronglyMeasurable
    · have ind : IndepFun (fun x : Fin n → X => score p θ (x i)) (fun x => score p θ (x j)) Q :=
        (iIndepFun_pi (X := fun _ : Fin n => score p θ)
          fun _ => (measurable_score h hθ).aemeasurable).indepFun hij
      have z : ∫ x, score p θ (x i) ∂Q = 0 :=
        (integral_comp_eval (μ := fun _ : Fin n => P θ) (f := score p θ)
          ml.aestronglyMeasurable).trans (score_mean h hθ)
      rw [ind.integral_fun_mul_eq_mul_integral (mi i).aestronglyMeasurable (mi j).aestronglyMeasurable,
        z, zero_mul]
  have sqi : Integrable (fun x : Fin n → X => (∑ i, score p θ (x i)) ^ 2) Q := by
    simp_rw [sq, Finset.sum_mul_sum]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ii i j
  have tot : ∫ x, (∑ i, score p θ (x i)) ^ 2 ∂Q = n * ∫ x, score p θ x ^ 2 ∂P θ := by
    simp_rw [sq (∑ i, _), Finset.sum_mul_sum]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ii i j]
    simp_rw [integral_finsetSum _ fun j _ => ii _ j, ev]
    simp
  have c : info (fun t => Measure.pi fun _ : Fin n => P t) (prodDensity p n) θ =
      ∫⁻ x, ENNReal.ofReal ((∑ i, score p θ (x i)) ^ 2) ∂Q :=
    lintegral_congr_ae ((score_prod_ae h hθ n).mono fun x hx => by simp only; rw [hx])
  rw [c, ← ofReal_integral_eq_lintegral_ofReal sqi (.of_forall fun x => sq_nonneg _), tot,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ← e]

/-- prob.statistics.cramer-rao.proof, parts (a), (b) and (c). -/
theorem cramerRao [SigmaFinite μ] :
    (Smooth μ Θ P p S → Measurable S → (∀ θ ∈ Θ, Integrable (fun x => S x ^ 2) (P θ)) →
      -- (a)
      (∀ θ ∈ Θ, DifferentiableAt ℝ (fun t => ∫ x, S x ∂P t) θ ∧
        (0 < info P p θ → info P p θ < ∞ →
          Var[S; P θ] ≥ deriv (fun t => ∫ x, S x ∂P t) θ ^ 2 / (info P p θ).toReal)) ∧
      ((∀ θ ∈ Θ, ∫ x, S x ∂P θ = θ) → ∀ θ ∈ Θ, 0 < info P p θ → info P p θ < ∞ →
        Var[S; P θ] ≥ 1 / (info P p θ).toReal) ∧
      -- (b)
      ∀ θ ∈ Θ, 0 < info P p θ → info P p θ < ∞ →
        (Var[S; P θ] = deriv (fun t => ∫ x, S x ∂P t) θ ^ 2 / (info P p θ).toReal ↔
          ∃ c : ℝ, ∀ᵐ x ∂P θ, S x - ∫ y, S y ∂P θ = c * score p θ x)) ∧
    -- (c)
    (Smooth μ Θ P p (fun _ => 0) → ∀ θ ∈ Θ, info P p θ < ∞ → ∀ n : ℕ,
      HasDensity (Measure.pi fun _ : Fin n => μ) (Measure.pi fun _ : Fin n => P θ)
        (prodDensity p n θ) ∧
      (∀ᵐ x ∂(Measure.pi fun _ : Fin n => P θ),
        score (prodDensity p n) θ x = ∑ i, score p θ (x i)) ∧
      info (fun t => Measure.pi fun _ : Fin n => P t) (prodDensity p n) θ = n * info P p θ) := by
  refine ⟨fun h hS hS2 => ⟨fun θ hθ => ⟨(mean_deriv hS hS2 h hθ).differentiableAt,
    inequality hS hS2 h hθ⟩, fun hu θ hθ h0 hI => ?_, fun θ hθ => equality hS hS2 h hθ⟩,
    fun h θ hθ hI n => ⟨?_, score_prod_ae h hθ n, info_prod h hθ hI n⟩⟩
  · have e : (fun t => ∫ x, S x ∂P t) =ᶠ[𝓝 θ] id := by
      filter_upwards [h.isOpen.mem_nhds hθ] with t ht using hu t ht
    have := inequality hS hS2 h hθ h0 hI
    rwa [e.deriv_eq, deriv_id, one_pow] at this
  · have := h.prob θ hθ
    exact (h.density θ hθ).pi n

end Arche.Lessons.Statistics.CramerRao
