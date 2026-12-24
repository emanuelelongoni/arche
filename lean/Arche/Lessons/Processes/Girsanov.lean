import Arche.Lessons.Brownian.Scaling
import Arche.Lessons.Processes.Poisson

/-!
Brownian motion with drift, on a finite interval and on the infinite one:
`prob.processes.girsanov.proof`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace Arche.Lessons.Processes.Girsanov
open Brownian.Shared

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

/-- The definition of Brownian motion for the times `0 ≤ t ≤ T`; the values of `B` at later times
do not matter. -/
structure IsBrownianOn (T : ℝ≥0) (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω) : Prop where
  measurable : ∀ t ≤ T, Measurable (B t)
  zero : ∀ ω, B 0 ω = 0
  continuous : ∀ᵐ ω ∂P, ContinuousOn (fun t => B t ω) (Iic T)
  increments : ∀ (m : ℕ) (t : Fin (m + 1) → ℝ≥0), t 0 = 0 → StrictMono t → t (Fin.last m) ≤ T →
    iIndepFun (fun (j : Fin m) ω => B (t j.succ) ω - B (t j.castSucc) ω) P ∧
    ∀ j : Fin m, P.map (fun ω => B (t j.succ) ω - B (t j.castSucc) ω) =
      gaussianReal 0 (t j.succ - t j.castSucc)

/-- A Brownian motion is one on every interval `[0, T]`. -/
theorem restrict (h : IsBrownian B P) (T : ℝ≥0) : IsBrownianOn T B P where
  measurable t _ := h.measurable t
  zero := h.zero
  continuous := by filter_upwards [h.continuous] with ω hω using hω.continuousOn
  increments m t t0 ht _ := h.increments m t t0 ht

/-- The factor `e^{θ B_T - θ² T / 2}`. -/
noncomputable def factor (θ : ℝ) (T : ℝ≥0) (B : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ :=
  Real.exp (θ * B T ω - θ ^ 2 * T / 2)

/-- `Q(A) = E(1_A e^{θ B_T - θ² T / 2})`. -/
noncomputable def drifted (P : Measure Ω) (θ : ℝ) (T : ℝ≥0) (B : ℝ≥0 → Ω → ℝ) : Measure Ω :=
  P.withDensity fun ω => ENNReal.ofReal (factor θ T B ω)

/-! ### Step 1: one normal variable -/

/-- `e^{θx - θ²δ/2} g_δ(x) = g_δ(x - θδ)`. -/
theorem complete_square (θ : ℝ) {δ : ℝ≥0} (hδ : δ ≠ 0) (x : ℝ) :
    Real.exp (θ * x - θ ^ 2 * δ / 2) * gaussianPDFReal 0 δ x = gaussianPDFReal 0 δ (x - θ * δ) := by
  have : (δ : ℝ) ≠ 0 := by exact_mod_cast hδ
  rw [gaussianPDFReal, gaussianPDFReal, mul_left_comm, ← Real.exp_add]
  congr 2
  field_simp
  ring

theorem one_variable (θ : ℝ) {δ : ℝ≥0} (hδ : δ ≠ 0) {s : Set ℝ} (hs : MeasurableSet s) :
    ∫⁻ x in s, ENNReal.ofReal (Real.exp (θ * x - θ ^ 2 * δ / 2)) ∂gaussianReal 0 δ =
      gaussianReal (θ * δ) δ s := by
  have m : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (θ * x - θ ^ 2 * δ / 2)) := by fun_prop
  rw [gaussianReal_of_var_ne_zero _ hδ, gaussianReal_of_var_ne_zero _ hδ, withDensity_apply _ hs,
    restrict_withDensity hs,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 δ) m]
  refine lintegral_congr fun x => ?_
  rw [Pi.mul_apply, gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
    mul_comm, complete_square θ hδ]
  simp [gaussianPDFReal]

/-! ### Step 2: all increments -/

theorem sum_steps {m : ℕ} (f : Fin (m + 1) → ℝ) :
    ∑ j : Fin m, (f j.succ - f j.castSucc) = f (Fin.last m) - f 0 := by
  simpa [Fin.castSucc_lt_last] using IsBrownian.telescope f (Fin.last m)

/-- The joint distribution of the increments with respect to `Q`, for a partition of `[0, T]`. -/
theorem joint (h : IsBrownianOn T B P) (θ : ℝ) {m : ℕ} {t : Fin (m + 1) → ℝ≥0} (t0 : t 0 = 0)
    (ht : StrictMono t) (hT : t (Fin.last m) = T) {s : Fin m → Set ℝ} (hs : ∀ j, MeasurableSet (s j)) :
    drifted P θ T B {ω | ∀ j, B (t j.succ) ω - B (t j.castSucc) ω ∈ s j} =
      ∏ j, gaussianReal (θ * (t j.succ - t j.castSucc : ℝ≥0)) (t j.succ - t j.castSucc) (s j) := by
  obtain ⟨h1, h2⟩ := h.increments m t t0 ht hT.le
  have hle (j : Fin (m + 1)) : t j ≤ T := hT ▸ ht.monotone (Fin.le_last j)
  have mD (j : Fin m) : Measurable fun ω => B (t j.succ) ω - B (t j.castSucc) ω :=
    (h.measurable _ (hle _)).sub (h.measurable _ (hle _))
  let δ : Fin m → ℝ≥0 := fun j => t j.succ - t j.castSucc
  have hδ (j : Fin m) : δ j ≠ 0 := (tsub_pos_of_lt (ht j.castSucc_lt_succ)).ne'
  let g : Fin m → ℝ → ℝ≥0∞ := fun j =>
    (s j).indicator fun x => ENNReal.ofReal (Real.exp (θ * x - θ ^ 2 * δ j / 2))
  have mg (j : Fin m) : Measurable (g j) := Measurable.indicator (by fun_prop) (hs j)
  have mE : MeasurableSet {ω | ∀ j, B (t j.succ) ω - B (t j.castSucc) ω ∈ s j} := by
    have : {ω | ∀ j, B (t j.succ) ω - B (t j.castSucc) ω ∈ s j} =
      ⋂ j, {ω | B (t j.succ) ω - B (t j.castSucc) ω ∈ s j} := by ext; simp
    rw [this]
    exact .iInter fun j => mD j (hs j)
  -- the factor is a product over the increments
  have split (ω : Ω) : ENNReal.ofReal (factor θ T B ω) = ∏ j, ENNReal.ofReal
      (Real.exp (θ * (B (t j.succ) ω - B (t j.castSucc) ω) - θ ^ 2 * δ j / 2)) := by
    have e1 := sum_steps fun j => B (t j) ω
    have e2 := sum_steps fun j => (t j : ℝ)
    simp only [hT, t0, h.zero, NNReal.coe_zero, sub_zero] at e1 e2
    rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le, ← Real.exp_sum,
      Finset.sum_sub_distrib, ← Finset.mul_sum, e1, ← Finset.sum_div, ← Finset.mul_sum]
    simp only [δ, NNReal.coe_sub (ht (Fin.castSucc_lt_succ)).le, e2, factor]
  rw [drifted, withDensity_apply _ mE, ← lintegral_indicator mE]
  have e : ∀ ω, {ω | ∀ j, B (t j.succ) ω - B (t j.castSucc) ω ∈ s j}.indicator
      (fun ω => ENNReal.ofReal (factor θ T B ω)) ω =
        ∏ j, g j (B (t j.succ) ω - B (t j.castSucc) ω) := fun ω => by
    by_cases hω : ∀ j, B (t j.succ) ω - B (t j.castSucc) ω ∈ s j
    · rw [indicator_of_mem hω, split]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp only [g, indicator_of_mem (hω j)]
    · rw [indicator_of_notMem hω]
      obtain ⟨j, hj⟩ := not_forall.1 hω
      exact (Finset.prod_eq_zero (Finset.mem_univ j) (indicator_of_notMem hj _)).symm
  rw [lintegral_congr e]
  refine (lintegral_prod_eq_prod_lintegral_of_indepFun _ _ (h1.comp g mg)
    fun j => (mg j).comp (mD j)).trans (Finset.prod_congr rfl fun j _ => ?_)
  rw [← one_variable θ (hδ j) (hs j), ← lintegral_indicator (hs j), ← h2 j,
    lintegral_map (mg j) (mD j)]
  rfl

theorem isProbabilityMeasure (h : IsBrownianOn T B P) (θ : ℝ) :
    IsProbabilityMeasure (drifted P θ T B) := by
  rcases eq_or_lt_of_le (zero_le : 0 ≤ T) with hT | hT
  · have := joint h θ (m := 0) (t := fun _ => 0) rfl (Subsingleton.strictMono (α := Fin 1) _) hT
      (s := fun _ => univ) fun _ => .univ
    exact ⟨by simpa using this⟩
  · have := joint h θ (m := 1) (t := ![0, T]) rfl (Fin.strictMono_iff_lt_succ.2 fun i => by
      fin_cases i; simpa using hT) rfl (s := fun _ => univ) fun _ => .univ
    exact ⟨by simpa using this⟩

/-- `W_t = B_t - θt` is a Brownian motion on `[0, T]` for `Q`. -/
theorem brownian (h : IsBrownianOn T B P) (θ : ℝ) :
    IsBrownianOn T (fun t ω => B t ω - θ * t) (drifted P θ T B) := by
  have := isProbabilityMeasure h θ
  -- a partition of `[0, T]`
  have full (m : ℕ) (t : Fin (m + 1) → ℝ≥0) (t0 : t 0 = 0) (ht : StrictMono t)
      (hT : t (Fin.last m) = T) :
      iIndepFun (fun (j : Fin m) ω => B (t j.succ) ω - θ * t j.succ -
        (B (t j.castSucc) ω - θ * t j.castSucc)) (drifted P θ T B) ∧
      ∀ j : Fin m, (drifted P θ T B).map (fun ω => B (t j.succ) ω - θ * t j.succ -
        (B (t j.castSucc) ω - θ * t j.castSucc)) = gaussianReal 0 (t j.succ - t j.castSucc) := by
    have hle (j : Fin (m + 1)) : t j ≤ T := hT ▸ ht.monotone (Fin.le_last j)
    have mD (j : Fin m) : Measurable fun ω => B (t j.succ) ω - B (t j.castSucc) ω :=
      (h.measurable _ (hle _)).sub (h.measurable _ (hle _))
    obtain ⟨h1, h2⟩ := (Poisson.indep_iff (P := drifted P θ T B) (fun j => (mD j).aemeasurable)
      fun j => gaussianReal (θ * (t j.succ - t j.castSucc : ℝ≥0)) (t j.succ - t j.castSucc)).2 (by
        refine (Measure.pi_eq fun s hs => ?_).symm
        rw [Measure.map_apply (measurable_pi_iff.2 mD) (.univ_pi hs), ← joint h θ t0 ht hT hs]
        congr 1; ext; simp)
    have e (j : Fin m) : (fun ω => B (t j.succ) ω - θ * t j.succ -
        (B (t j.castSucc) ω - θ * t j.castSucc)) =
          (fun x => x - θ * (t j.succ - t j.castSucc : ℝ≥0)) ∘
            fun ω => B (t j.succ) ω - B (t j.castSucc) ω := by
      funext ω
      simp only [Function.comp, NNReal.coe_sub (ht j.castSucc_lt_succ).le]; ring
    refine ⟨(h1.comp (fun j x => x - θ * (t j.succ - t j.castSucc : ℝ≥0))
      fun j => by fun_prop).congr fun j => .of_eq (e j).symm, fun j => ?_⟩
    rw [e, ← Measure.map_map (by fun_prop) (mD j), h2 j, gaussianReal_map_sub_const, sub_self]
  refine ⟨fun t ht => (h.measurable t ht).sub_const _, fun ω => by simp [h.zero], ?_,
    fun m t t0 ht hT => ?_⟩
  · have : ∀ᵐ ω ∂drifted P θ T B, ContinuousOn (fun t => B t ω) (Iic T) :=
      withDensity_absolutelyContinuous _ _ h.continuous
    filter_upwards [this] with ω hω
    exact hω.sub (by fun_prop)
  · rcases eq_or_lt_of_le hT with hT | hT
    · exact full m t t0 ht hT
    · obtain ⟨h1, h2⟩ := full (m + 1) (Fin.snoc t T) (by simpa using t0) (by
        refine Fin.strictMono_iff_lt_succ.2 fun j => ?_
        refine Fin.lastCases ?_ (fun j => ?_) j
        · simpa using hT
        · rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact ht j.castSucc_lt_succ) (by simp)
      have a := h1.precomp (Fin.castSucc_injective m)
      have b := fun j : Fin m => h2 j.castSucc
      simp only [Fin.succ_castSucc, Fin.snoc_castSucc] at a b
      exact ⟨a, b⟩

/-! ### Step 3: the infinite interval -/

/-- The paths with `x(n) / n → 0`, for integers `n`. -/
def slow : Set (ℝ≥0 → ℝ) := {x | Tendsto (fun n : ℕ => x n / n) atTop (𝓝 0)}

theorem measurableSet_slow : MeasurableSet slow :=
  measurableSet_tendsto _ fun n => (measurable_pi_apply (n : ℝ≥0)).div_const _

variable {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {W : ℝ≥0 → Ω' → ℝ} {θ : ℝ}

/-- `(W_t + θt) / t → θ`. -/
theorem drift_limit (hW : IsBrownian W P') (θ : ℝ) :
    ∀ᵐ ω ∂P', Tendsto (fun t : ℝ≥0 => (W t ω + θ * t) / t) atTop (𝓝 θ) := by
  filter_upwards [Brownian.Scaling.tendsto_div hW] with ω hω
  have := hω.add_const θ
  rw [zero_add] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have : (t : ℝ) ≠ 0 := by positivity
  field_simp

theorem slow_brownian (h : IsBrownian B P) : P.map (fun ω t => B t ω) slowᶜ = 0 := by
  rw [Measure.map_apply (measurable_pi_iff.2 h.measurable) measurableSet_slow.compl]
  have : ∀ᵐ ω ∂P, (fun t => B t ω) ∈ slow := by
    filter_upwards [Brownian.Scaling.tendsto_div h] with ω hω
    exact (hω.comp tendsto_natCast_atTop_atTop).congr fun n => by simp
  exact this

theorem slow_drift (hW : IsBrownian W P') (hθ : θ ≠ 0) :
    P'.map (fun ω t => W t ω + θ * t) slow = 0 := by
  rw [Measure.map_apply (measurable_pi_iff.2 fun t => (hW.measurable t).add_const _)
    measurableSet_slow]
  have : ∀ᵐ ω ∂P', (fun t : ℝ≥0 => W t ω + θ * t) ∉ slow := by
    filter_upwards [drift_limit hW θ] with ω hω hs
    refine hθ (tendsto_nhds_unique ((hω.comp tendsto_natCast_atTop_atTop).congr fun n => ?_) hs)
    simp
  exact measure_eq_zero_iff_ae_notMem.2 this

/-- **`prob.processes.girsanov.proof`.** Let `B` be a Brownian motion on `[0, T]` for `P`, let
`θ ∈ ℝ` and `Q(A) = E(1_A e^{θ B_T - θ² T / 2})`. Then `Q` is a probability, and
`W_t = B_t - θt`, `0 ≤ t ≤ T`, is a Brownian motion with respect to `Q`.
On the infinite interval let `θ ≠ 0`, and let `B` and `W` be Brownian motions. Almost surely
`B_t / t → 0` and `(W_t + θt) / t → θ`. So there is an event about paths that has the probability `1`
for `B` and `0` for `W_t + θt`, and neither of the two distributions on the paths has a density
with respect to the other. -/
theorem girsanov :
    (∀ (T : ℝ≥0) (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω), IsBrownianOn T B P → ∀ θ : ℝ,
      (∀ A, MeasurableSet A → (drifted P θ T B).real A =
        ∫ ω in A, Real.exp (θ * B T ω - θ ^ 2 * T / 2) ∂P) ∧
      IsProbabilityMeasure (drifted P θ T B) ∧
      IsBrownianOn T (fun t ω => B t ω - θ * t) (drifted P θ T B)) ∧
    ∀ (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (W : ℝ≥0 → Ω' → ℝ) (P' : Measure Ω'),
      IsBrownian B P → IsBrownian W P' → ∀ θ : ℝ, θ ≠ 0 →
      (∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 => B t ω / t) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂P', Tendsto (fun t : ℝ≥0 => (W t ω + θ * t) / t) atTop (𝓝 θ)) ∧
      (∃ E : Set (ℝ≥0 → ℝ), MeasurableSet E ∧ P.map (fun ω t => B t ω) E = 1 ∧
        P'.map (fun ω t => W t ω + θ * t) E = 0) ∧
      (¬ ∃ D : (ℝ≥0 → ℝ) → ℝ≥0∞, P'.map (fun ω t => W t ω + θ * t) =
        (P.map fun ω t => B t ω).withDensity D) ∧
      ¬ ∃ D : (ℝ≥0 → ℝ) → ℝ≥0∞, P.map (fun ω t => B t ω) =
        (P'.map fun ω t => W t ω + θ * t).withDensity D := by
  refine ⟨fun T B P h θ => ⟨fun A hA => ?_, isProbabilityMeasure h θ, brownian h θ⟩,
    fun B P W P' h hW θ hθ => ?_⟩
  · have m : Measurable fun ω => Real.exp (θ * B T ω - θ ^ 2 * T / 2) :=
      Real.measurable_exp.comp (((h.measurable T le_rfl).const_mul θ).sub_const _)
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le)
      m.aestronglyMeasurable, measureReal_def, drifted, withDensity_apply _ hA]
    rfl
  · have := h.isProbabilityMeasure
    have := hW.isProbabilityMeasure
    have mB : Measurable fun ω t => B t ω := measurable_pi_iff.2 h.measurable
    have mW : Measurable fun ω (t : ℝ≥0) => W t ω + θ * t :=
      measurable_pi_iff.2 fun t => (hW.measurable t).add_const _
    have b := slow_brownian h
    have w := slow_drift hW hθ
    refine ⟨Brownian.Scaling.tendsto_div h, drift_limit hW θ,
      ⟨slow, measurableSet_slow, (prob_compl_eq_zero_iff measurableSet_slow).1 b, w⟩, ?_, ?_⟩
    · rintro ⟨D, hD⟩
      have : P'.map (fun ω (t : ℝ≥0) => W t ω + θ * t) slowᶜ = 0 := by
        rw [hD]; exact withDensity_absolutelyContinuous _ _ b
      rw [prob_compl_eq_zero_iff measurableSet_slow, w] at this
      exact zero_ne_one this
    · rintro ⟨D, hD⟩
      have : P.map (fun ω t => B t ω) slow = 0 := by
        rw [hD]; exact withDensity_absolutelyContinuous _ _ w
      rw [(prob_compl_eq_zero_iff measurableSet_slow).1 b] at this
      exact one_ne_zero this

end Arche.Lessons.Processes.Girsanov
