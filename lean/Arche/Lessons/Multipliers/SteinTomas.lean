import Arche.Lessons.Multipliers.Arc

/-!
# The restriction theorem of Stein and Tomas for the circle

The certificate of `ana.restriction.stein-tomas.proof`: steps 1, 5 and 6. Step 2 is in `Arc`, step 3
in `Slices` and step 4 in `Fractional`. As in `Arche.Lessons.FourierMeans.Knapp`, the circle with its
arc length is parametrised by the angle `t ∈ (-π, π]`, with the point `(sin t, cos t)`.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology FourierTransform Real ComplexConjugate SchwartzMap
  RealInnerProductSpace

namespace Arche.Lessons.Multipliers.SteinTomas
noncomputable section
open Slices Arc Interpolation

/-- The point of the circle with the angle `t` from the highest point. -/
def pt (t : ℝ) : Pl := !₂[Real.sin t, Real.cos t]

/-- The arc length, as a measure for the angle. -/
def σ : Measure ℝ := volume.restrict (Ioc (-π) π)

instance : IsFiniteMeasure σ := by unfold σ; infer_instance

lemma pt_cont : Continuous pt := by unfold pt; fun_prop

lemma fcont {f : Pl → ℂ} (h : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (by exact continuous_inner) h

/-! ### Step 1: one arc is enough -/

/-- The rotation by a right angle. -/
def rot : Pl ≃ₗᵢ[ℝ] Pl where
  toFun x := !₂[x 1, -x 0]
  invFun x := !₂[-x 1, x 0]
  map_add' x y := by ext i; fin_cases i <;> simp; ring
  map_smul' c x := by ext i; fin_cases i <;> simp
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  norm_map' x := by
    simp only [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    congr 1; simp; ring

lemma rot_pt (t : ℝ) : rot (pt t) = pt (t + π / 2) := by
  ext i; fin_cases i <;> simp [rot, pt, Real.sin_add_pi_div_two, Real.cos_add_pi_div_two]

/-- The integral over the highest arc. -/
lemma top_arc {f : Pl → ℂ} (hf : Integrable f) :
    ∫ t in (-(π / 4))..(π / 4), ‖𝓕 f (pt t)‖ ^ 2 ≤ √2 * I f := by
  let g : ℝ → ℝ := fun s => ‖𝓕 f !₂[s, ψ s]‖ ^ 2
  have cg : Continuous g := by
    have := fcont hf
    have := ψ_cont
    have c : Continuous fun s : ℝ => (!₂[s, ψ s] : Pl) := by fun_prop
    exact ((fcont hf).comp c).norm.pow 2
  have p4 : -(π / 4) ≤ π / 4 := by linarith [Real.pi_pos]
  have co (t : ℝ) (ht : t ∈ Icc (-(π / 4)) (π / 4)) : √2 / 2 ≤ Real.cos t := by
    rw [← Real.cos_pi_div_four, ← Real.cos_abs t]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg t) (by linarith [Real.pi_pos]) (abs_le.2 ht)
  have s2 : 0 < √2 := by positivity
  have s22 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have eg (t : ℝ) (ht : t ∈ Icc (-(π / 4)) (π / 4)) : ‖𝓕 f (pt t)‖ ^ 2 = g (Real.sin t) := by
    have : ψ (Real.sin t) = Real.cos t := by
      rw [ψ, ← Real.cos_sq']
      exact Real.sqrt_sq ((by positivity : (0 : ℝ) ≤ √2 / 2).trans (co t ht))
    simp only [g, this]; rfl
  have g0 (s) : 0 ≤ g s := by positivity
  have sub : ∫ t in (-(π / 4))..(π / 4), g (Real.sin t) * Real.cos t =
      ∫ s in (-(√2 / 2))..(√2 / 2), g s := by
    have := intervalIntegral.integral_comp_mul_deriv (a := -(π / 4)) (b := π / 4) (f := Real.sin)
      (f' := Real.cos) (g := g) (fun x _ => Real.hasDerivAt_sin x) Real.continuous_cos.continuousOn cg
    rw [Real.sin_neg, Real.sin_pi_div_four] at this
    exact this
  have le45 : √2 / 2 ≤ 4 / 5 := by nlinarith
  have cχg : Continuous fun s => χ s * g s := χ_cont.mul cg
  calc ∫ t in (-(π / 4))..(π / 4), ‖𝓕 f (pt t)‖ ^ 2
      ≤ ∫ t in (-(π / 4))..(π / 4), √2 * (g (Real.sin t) * Real.cos t) := by
        refine intervalIntegral.integral_mono_on p4 ?_ ?_ fun t ht => ?_
        · exact (((fcont hf).comp pt_cont).norm.pow 2).intervalIntegrable _ _
        · exact Continuous.intervalIntegrable (by fun_prop) _ _
        · rw [eg t ht]
          have := mul_le_mul_of_nonneg_left (co t ht) s2.le
          have a : 1 ≤ √2 * Real.cos t := by nlinarith
          nlinarith [g0 (Real.sin t)]
    _ = √2 * ∫ s in (-(√2 / 2))..(√2 / 2), g s := by rw [intervalIntegral.integral_const_mul, sub]
    _ = √2 * ∫ s in (-(√2 / 2))..(√2 / 2), χ s * g s := by
        congr 1
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_le (by linarith)] at hs
        rw [χ_one, one_mul]
        nlinarith [hs.1, hs.2]
    _ ≤ √2 * I f := by
        gcongr
        exact intervalIntegral.integral_mono_interval (by linarith) (by linarith) le45
          (.of_forall fun s => mul_nonneg (χ_mem s).1 (g0 s)) (cχg.intervalIntegrable _ _)

lemma rot_fourier (f : Pl → ℂ) (j : ℕ) (t : ℝ) :
    𝓕 (f ∘ rot^[j]) (pt t) = 𝓕 f (pt (t + j * (π / 2))) := by
  induction j generalizing t with
  | zero => simp
  | succ j ih =>
    have a : f ∘ rot^[j + 1] = (f ∘ rot^[j]) ∘ rot := by
      rw [Function.iterate_succ]; rfl
    have b := Real.fourier_comp_linearIsometry rot (f ∘ rot^[j]) (pt t)
    refine (congrArg (fun h : Pl → ℂ => (𝓕 h : Pl → ℂ) (pt t)) a).trans (b.trans ?_)
    refine (congrArg (𝓕 (f ∘ rot^[j])) (rot_pt t)).trans ((ih _).trans ?_)
    exact congrArg (fun s => 𝓕 f (pt s)) (by push_cast; ring)

lemma rot_mp (j : ℕ) : MeasurePreserving (rot^[j]) volume volume := rot.measurePreserving.iterate j

/-- Step 1. -/
lemma one_arc {f : Pl → ℂ} (hf : Integrable f) :
    ∫ t in (-π)..π, ‖𝓕 f (pt t)‖ ^ 2 ≤ √2 * ∑ j ∈ Finset.range 4, I (f ∘ rot^[j]) := by
  let g : ℝ → ℝ := fun t => ‖𝓕 f (pt t)‖ ^ 2
  have cg : Continuous g := ((fcont hf).comp pt_cont).norm.pow 2
  have per : Function.Periodic g (2 * π) := fun t => by simp [g, pt]
  have int (a b : ℝ) : IntervalIntegrable g volume a b := cg.intervalIntegrable a b
  have hj (j : ℕ) : Integrable (f ∘ rot^[j]) := (rot_mp j).integrable_comp_of_integrable hf
  have part (j : ℕ) : ∫ t in (-(π / 4) + j * (π / 2))..(-(π / 4) + (j + 1 : ℕ) * (π / 2)), g t ≤
      √2 * I (f ∘ rot^[j]) := by
    refine le_trans (le_of_eq ?_) (top_arc (hj j))
    simp_rw [rot_fourier]
    rw [intervalIntegral.integral_comp_add_right (fun t => ‖𝓕 f (pt t)‖ ^ 2)]
    congr 1; push_cast; ring
  have shift : ∫ t in (-π)..π, g t = ∫ t in (-(π / 4))..(-(π / 4) + 2 * π), g t := by
    have := per.intervalIntegral_add_eq (-π) (-(π / 4))
    rwa [show -π + 2 * π = π by ring] at this
  have sum := intervalIntegral.sum_integral_adjacent_intervals (n := 4) (f := g) (μ := volume)
    (a := fun j : ℕ => -(π / 4) + j * (π / 2)) fun j _ => int _ _
  change ∫ t in (-π)..π, g t ≤ _
  rw [shift, Finset.mul_sum]
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun j _ => part j)
  rw [sum]
  congr 1 <;> push_cast <;> ring

/-- The bound with the exponent `6/5`, for all functions in `L¹`. -/
lemma six_fifths : ∃ C : ℝ≥0, ∀ f : Pl → ℂ, Measurable f → Integrable f →
    eLpNorm (fun t => 𝓕 f (pt t)) 2 σ ≤ C * eLpNorm f (ENNReal.ofReal (6 / 5)) volume := by
  obtain ⟨B, hB⟩ := arc_bound
  refine ⟨(Real.toNNReal √2 * (4 * B)) ^ (1 / 2 : ℝ), fun f mf hf => ?_⟩
  set L := eLpNorm f (ENNReal.ofReal (6 / 5)) volume
  have cg : Continuous fun t => 𝓕 f (pt t) := (fcont hf).comp pt_cont
  have sq : ∫⁻ t, ‖𝓕 f (pt t)‖ₑ ^ (2 : ℝ) ∂σ ≤ (Real.toNNReal √2 * (4 * B)) * L ^ (2 : ℝ) := by
    have int : Integrable (fun t => ‖𝓕 f (pt t)‖ ^ 2) (volume.restrict (Ioc (-π) π)) :=
      (cg.norm.pow 2).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    calc _ = ENNReal.ofReal (∫ t in (-π)..π, ‖𝓕 f (pt t)‖ ^ 2) := by
          rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
            ofReal_integral_eq_lintegral_ofReal int (.of_forall fun t => sq_nonneg _)]
          refine lintegral_congr fun t => ?_
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two]
          norm_num
      _ ≤ ENNReal.ofReal (√2 * ∑ j ∈ Finset.range 4, I (f ∘ rot^[j])) :=
          ENNReal.ofReal_le_ofReal (one_arc hf)
      _ = ENNReal.ofReal √2 * ∑ j ∈ Finset.range 4, ENNReal.ofReal (I (f ∘ rot^[j])) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg fun j _ => I_nonneg _]
      _ ≤ ENNReal.ofReal √2 * ∑ _j ∈ Finset.range 4, B * L ^ (2 : ℝ) := by
          gcongr with j _
          refine (hB _ (mf.comp (rot_mp j).measurable)
            ((rot_mp j).integrable_comp_of_integrable hf)).trans_eq ?_
          rw [eLpNorm_comp_measurePreserving hf.aestronglyMeasurable (rot_mp j)]
      _ = _ := by simp [ENNReal.ofReal]; ring
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    cg.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat]
  refine (ENNReal.rpow_le_rpow sq (by norm_num)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
    ENNReal.coe_rpow_of_nonneg _ (by norm_num)]
  push_cast
  norm_num

/-! ### Step 5: part (a) -/

/-- The kernel of the restriction operator. -/
def K (x : Pl) (t : ℝ) : ℂ := Complex.exp (↑(-2 * π * ⟪x, pt t⟫) * Complex.I)

lemma K_norm (x : Pl) (t : ℝ) : ‖K x t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma K_cont : Continuous (Function.uncurry K) := by
  have := pt_cont
  unfold K Function.uncurry; fun_prop

lemma K_op (f : Pl → ℂ) : op K volume f = fun t => 𝓕 f (pt t) := by
  ext t; rw [Real.fourier_eq']; rfl

lemma one_bound {f : Pl → ℂ} (hf : Integrable f) :
    eLpNorm (fun t => 𝓕 f (pt t)) 2 σ ≤ (Real.toNNReal (2 * π) ^ (1 / 2 : ℝ) : ℝ≥0) *
      eLpNorm f 1 volume := by
  rw [eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable]
  refine (eLpNorm_le_of_ae_eNorm_bound (C := ∫⁻ x, ‖f x‖ₑ)
    ((fcont hf).comp pt_cont).aestronglyMeasurable (.of_forall fun t => ?_)).trans_eq ?_
  · change ‖(fun t => 𝓕 f (pt t)) t‖ₑ ≤ _
    rw [← K_op]
    refine (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun x => ?_)
    rw [eNorm_mul, ← ofReal_norm, K_norm]; simp
  · have : σ univ = Real.toNNReal (2 * π) := by
      rw [σ, Measure.restrict_apply_univ, Real.volume_Ioc, ENNReal.ofReal]; congr 2; ring
    rw [this, ← ENNReal.coe_rpow_of_nonneg _ (by norm_num)]
    norm_num [mul_comm]

/-- Part (a) for all functions in `L¹`. -/
lemma restriction {p : ℝ} (h1 : 1 ≤ p) (h2 : p ≤ 6 / 5) : ∃ C : ℝ≥0, ∀ f : Pl → ℂ, Integrable f →
    eLpNorm (fun t => 𝓕 f (pt t)) 2 σ ≤ C * eLpNorm f (ENNReal.ofReal p) volume := by
  rcases h1.eq_or_lt with rfl | h1
  · exact ⟨_, fun f hf => by rw [ENNReal.ofReal_one]; exact one_bound hf⟩
  obtain ⟨B, hB⟩ := six_fifths
  rcases h2.eq_or_lt with rfl | h2
  · refine ⟨B, fun f hf => ?_⟩
    obtain ⟨g, sg, hg⟩ := hf.aestronglyMeasurable
    rw [← K_op, op_congr hg, K_op, eLpNorm_congr_ae hg]
    exact hB g sg.measurable (hf.congr hg)
  let θ : ℝ := 6 * (1 - p⁻¹)
  have p0 : 0 < p := by linarith
  have t0 : 0 < θ := by have := inv_lt_one_of_one_lt₀ h1; simp only [θ]; linarith
  have t1 : θ < 1 := by
    have := (inv_lt_inv₀ (by norm_num) p0).2 h2
    simp only [θ]; norm_num at this; linarith
  have inv {a : ℝ} (ha : 0 < a) : (ENNReal.ofReal a)⁻¹ = ENNReal.ofReal a⁻¹ :=
    (ENNReal.ofReal_inv_of_pos ha).symm
  refine ⟨2 * ((Real.toNNReal (2 * π) ^ (1 / 2 : ℝ)) ^ (1 - θ) * B ^ θ), fun f hf => ?_⟩
  have := interp (ν := σ) (p := ENNReal.ofReal p) (q := 2) (q₀ := 2) (q₁ := 2) K_cont.measurable
    (fun x t => (K_norm x t).le) (by norm_num) (by norm_num) ⟨t0, t1⟩
    (p₀ := 1) (p₁ := ENNReal.ofReal (6 / 5))
    (by
      rw [inv p0, inv (by norm_num), inv_one, mul_one, ← ENNReal.ofReal_mul t0.le,
        ← ENNReal.ofReal_add (by linarith) (by positivity)]
      congr 1; simp only [θ]; ring)
    (by
      rw [← add_mul, ← ENNReal.ofReal_add (by linarith) t0.le]; simp)
    (fun f _ _ hf => by rw [K_op]; exact one_bound hf)
    (fun f mf _ hf => by rw [K_op]; exact hB f mf hf) hf
  rw [K_op] at this
  refine this.trans_eq ?_
  push_cast; ring

/-! ### Step 6: part (b) -/

/-- `Eg(x) = ∫_S g(ω) e^(2πi x·ω) dσ(ω)`. -/
def E (g : ℝ → ℂ) (x : Pl) : ℂ := ∫ t, g t * Complex.exp (↑(2 * π * ⟪x, pt t⟫) * Complex.I) ∂σ

lemma E_cont {g : ℝ → ℂ} (hg : Integrable g σ) : Continuous (E g) := by
  have := pt_cont
  refine continuous_of_dominated (bound := fun t => ‖g t‖) (fun x => ?_) (fun x => ?_) hg.norm ?_
  · exact hg.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop))
  · exact .of_forall fun t => by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  · exact .of_forall fun t => by fun_prop

lemma E_bdd (g : ℝ → ℂ) (x : Pl) : ‖E g x‖ ≤ ∫ t, ‖g t‖ ∂σ := by
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp_rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- The duality of the two operators, by Fubini's theorem. -/
lemma dual {f : Pl → ℂ} (hf : Integrable f) {g : ℝ → ℂ} (hg : Integrable g σ) :
    ∫ x, f x * conj (E g x) = ∫ t, 𝓕 f (pt t) * conj (g t) ∂σ := by
  have hg' : Integrable (fun t => conj (g t)) σ :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hg
  have int : Integrable (Function.uncurry fun (x : Pl) (t : ℝ) => K x t * (f x * conj (g t)))
      (volume.prod σ) :=
    (hf.mul_prod hg').bdd_mul (c := 1) K_cont.aestronglyMeasurable
      (.of_forall fun z => (K_norm z.1 z.2).le)
  calc ∫ x, f x * conj (E g x) = ∫ x, ∫ t, K x t * (f x * conj (g t)) ∂σ := by
        congr 1; ext x
        rw [E, ← integral_conj, ← integral_const_mul]
        congr 1; ext t
        rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, K]
        have : (↑(2 * π * ⟪x, pt t⟫) * -Complex.I : ℂ) = ↑(-2 * π * ⟪x, pt t⟫) * Complex.I := by
          push_cast; ring
        rw [this]; ring
    _ = ∫ t, ∫ x, K x t * (f x * conj (g t)) ∂volume ∂σ := integral_integral_swap int
    _ = _ := by
        congr 1; ext t
        rw [← congrFun (K_op f) t, op, ← integral_mul_const]
        congr 1; ext x; ring

/-- Part (b). -/
lemma extension : ∃ C : ℝ≥0, ∀ g : ℝ → ℂ, MemLp g 2 σ →
    eLpNorm (E g) 6 volume ≤ C * eLpNorm g 2 σ := by
  obtain ⟨C, hC⟩ := restriction (p := 6 / 5) (by norm_num) le_rfl
  refine ⟨C, fun g hg => ?_⟩
  have g1 : Integrable g σ := hg.integrable (by norm_num)
  have cE := E_cont g1
  set G := eLpNorm g 2 σ
  let u : Pl → ℝ≥0∞ := fun x => ‖E g x‖ₑ ^ (6 : ℝ)
  -- the bound on a ball
  have ball (i : ℕ) : ∫⁻ x in Metric.closedBall 0 (i : ℝ), u x ≤ (C * G) ^ (6 : ℝ) := by
    let b := Metric.closedBall (0 : Pl) (i : ℝ)
    have mb : MeasurableSet b := measurableSet_closedBall
    let f : Pl → ℂ := b.indicator fun x => (‖E g x‖ ^ 4 : ℝ) * E g x
    have cf : Continuous fun x => ((‖E g x‖ ^ 4 : ℝ) : ℂ) * E g x := by fun_prop
    have hf : Integrable f := (integrable_indicator_iff mb).2
      (cf.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
    set J := ∫⁻ x in b, u x with hJ
    have ne (x : Pl) : ‖f x‖ₑ ^ (6 / 5 : ℝ) = b.indicator u x := by
      by_cases hx : x ∈ b
      · simp only [f, u, indicator_of_mem hx]
        rw [eNorm_mul, ← ofReal_norm (_ : ℂ), Complex.norm_real, Real.norm_of_nonneg (by positivity),
          ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ← pow_succ, ← ENNReal.rpow_natCast,
          ← ENNReal.rpow_mul]
        norm_num
      · simp [f, hx]
    have nf : eLpNorm f (ENNReal.ofReal (6 / 5)) volume = J ^ (5 / 6 : ℝ) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp) ENNReal.ofReal_ne_top
        hf.aestronglyMeasurable, ENNReal.toReal_ofReal (by norm_num)]
      simp_rw [ne]
      rw [lintegral_indicator mb]
      norm_num [hJ]
    have Jfin : J ≠ ⊤ := by
      have : J ≤ ∫⁻ _x in b, ENNReal.ofReal (∫ t, ‖g t‖ ∂σ) ^ (6 : ℝ) := by
        refine lintegral_mono fun x => ?_
        simp only [u]
        rw [← ofReal_norm]
        exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (E_bdd g x)) (by norm_num)
      refine ne_top_of_le_ne_top ?_ this
      rw [setLIntegral_const]
      exact ENNReal.mul_ne_top (by simp) (isCompact_closedBall _ _).measure_lt_top.ne
    have eq : J = ‖∫ x, f x * conj (E g x)‖ₑ := by
      have e (x) : f x * conj (E g x) = ((b.indicator (fun x => ‖E g x‖ ^ 6) x : ℝ) : ℂ) := by
        by_cases hx : x ∈ b
        · simp only [f, indicator_of_mem hx]
          rw [mul_assoc, Complex.mul_conj']; push_cast; ring
        · simp [f, hx]
      simp_rw [e]
      have int : Integrable (fun x => ‖E g x‖ ^ 6) (volume.restrict b) :=
        (cE.norm.pow 6).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
      rw [integral_complex_ofReal, ← ofReal_norm, Complex.norm_real, integral_indicator mb,
        Real.norm_of_nonneg (integral_nonneg fun x => by positivity),
        ofReal_integral_eq_lintegral_ofReal int (.of_forall fun x => pow_nonneg (norm_nonneg _) 6)]
      refine lintegral_congr fun x => ?_
      simp only [u]
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
      norm_num
    have le : J ≤ C * J ^ (5 / 6 : ℝ) * G := by
      have cF : Continuous fun t => 𝓕 f (pt t) := (fcont hf).comp pt_cont
      calc J = ‖∫ t, 𝓕 f (pt t) * conj (g t) ∂σ‖ₑ := by rw [eq, dual hf g1]
        _ ≤ ∫⁻ t, ‖𝓕 f (pt t)‖ₑ * ‖g t‖ₑ ∂σ := by
            refine (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun t => ?_)
            rw [eNorm_mul, ← ofReal_norm (conj _), RCLike.norm_conj, ofReal_norm]
        _ ≤ (∫⁻ t, ‖𝓕 f (pt t)‖ₑ ^ (2 : ℝ) ∂σ) ^ (1 / 2 : ℝ) *
            (∫⁻ t, ‖g t‖ₑ ^ (2 : ℝ) ∂σ) ^ (1 / 2 : ℝ) :=
            ENNReal.lintegral_mul_le_Lp_mul_Lq σ (by constructor <;> norm_num)
              cF.measurable.eNorm.aemeasurable hg.aestronglyMeasurable.eNorm
        _ = eLpNorm (fun t => 𝓕 f (pt t)) 2 σ * G := by
            simp only [G]
            rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
              cF.aestronglyMeasurable, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero
              ENNReal.ofNat_ne_top hg.aestronglyMeasurable]
            simp
        _ ≤ _ := by
            gcongr
            rw [← nf]
            exact hC f hf
    rcases eq_or_ne J 0 with J0 | J0
    · rw [J0]; exact zero_le
    have root : J ^ (1 / 6 : ℝ) ≤ C * G := by
      have a : J ^ (5 / 6 : ℝ) ≠ 0 := by simp [J0, Jfin]
      have b : J ^ (5 / 6 : ℝ) ≠ ⊤ := by simp [J0, Jfin]
      have c : J ^ (1 / 6 : ℝ) * J ^ (5 / 6 : ℝ) = J := by
        rw [← ENNReal.rpow_add _ _ J0 Jfin]; norm_num
      refine (ENNReal.mul_le_mul_iff_left a b).1 ?_
      rw [c]
      refine le.trans_eq ?_
      ring
    calc J = (J ^ (1 / 6 : ℝ)) ^ (6 : ℝ) := by rw [← ENNReal.rpow_mul]; norm_num
      _ ≤ _ := ENNReal.rpow_le_rpow root (by norm_num)
  -- let the ball grow
  have all : ∫⁻ x, u x ≤ (C * G) ^ (6 : ℝ) := by
    have U : ⋃ i : ℕ, Metric.closedBall (0 : Pl) (i : ℝ) = univ := Metric.iUnion_closedBall_nat 0
    have mono : Monotone fun i : ℕ => Metric.closedBall (0 : Pl) (i : ℝ) := fun i j h =>
      Metric.closedBall_subset_closedBall (by exact_mod_cast h)
    rw [← setLIntegral_univ, ← U, setLIntegral_iUnion_of_directed _ mono.directed_le]
    exact iSup_le ball
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) cE.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat]
  refine (ENNReal.rpow_le_rpow all (by norm_num)).trans_eq ?_
  rw [← ENNReal.rpow_mul]; norm_num

/-- **`ana.restriction.stein-tomas.proof`.** (a) For `1 ≤ p ≤ 6/5` the transform of a Schwartz
function, restricted to the unit circle, has a norm in `L²(σ)` of at most `C ‖f‖_p`. (b) The
operator `E` is bounded from `L²(σ)` to `L⁶`. -/
theorem stein_tomas :
    (∀ p : ℝ, 1 ≤ p → p ≤ 6 / 5 → ∃ C : ℝ≥0, ∀ f : 𝓢(Pl, ℂ),
      eLpNorm (fun t => 𝓕 (f : Pl → ℂ) (pt t)) 2 σ ≤ C * eLpNorm f (ENNReal.ofReal p) volume) ∧
    ∃ C : ℝ≥0, ∀ g : ℝ → ℂ, MemLp g 2 σ → eLpNorm (E g) 6 volume ≤ C * eLpNorm g 2 σ :=
  ⟨fun _ h1 h2 => (restriction h1 h2).imp fun _ h f => h f f.integrable, extension⟩

end
end Arche.Lessons.Multipliers.SteinTomas
