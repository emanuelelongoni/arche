import Arche.Lessons.LebesgueMeasure.Differentiation
import Arche.Lessons.Astra.AnaDensityAnalysis1.Decomposition

/-! Recovering a finite measure's density on Euclidean space by open balls. -/

set_option autoImplicit false

namespace Arche.Lessons.Astra.AnaDensityAnalysis1.Derivative

open Set Metric MeasureTheory Filter Topology
open scoped ENNReal
open Arche.Lessons.LebesgueMeasure.Maximal

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ} (σ : Measure (E n)) [IsFiniteMeasure σ] {N : Set (E n)}

/-- For each open U containing the complement of the support set, use the open
maximal level set of σ restricted to U as an envelope. The bound 'weak' uses
a finite subcover of each compact set, then disjoint balls with triples covering it. -/
private theorem level_null (hσ : σ Nᶜ = 0) {t : ℝ≥0∞} (ht : t ≠ 0) (hf : t ≠ ∞) :
    volume {x | x ∈ Nᶜ ∧ ∃ᶠ r in 𝓝[>] (0 : ℝ), t < σ (ball x r) / volume (ball x r)} = 0 := by
  let B := {x | x ∈ Nᶜ ∧ ∃ᶠ r in 𝓝[>] (0 : ℝ), t < σ (ball x r) / volume (ball x r)}
  have bound (U : Set (E n)) (sub : Nᶜ ⊆ U) (hu : IsOpen U) :
      volume B ≤ factor (E n) * (σ U / t) := by
    have incl : B ⊆ {x | t < maximal volume (σ.restrict U) x} := by
      intro x hx
      have ev : ∀ᶠ r in 𝓝[>] (0 : ℝ), ball x r ⊆ U :=
        (eventually_ball_subset (hu.mem_nhds (sub hx.1))).filter_mono nhdsWithin_le_nhds
      obtain ⟨r,⟨hr,hs⟩,h⟩ := ((Eventually.and self_mem_nhdsWithin ev).and_frequently hx.2).exists
      change 0 < r at hr
      change t < maximal volume (σ.restrict U) x
      unfold maximal
      refine lt_iSup_iff.mpr ⟨r,lt_iSup_iff.mpr ⟨hr,?_⟩⟩
      rwa [Measure.restrict_apply measurableSet_ball, inter_eq_left.mpr hs]
    have w := weak volume (σ.restrict U) ht hf
    rw [Measure.restrict_apply_univ] at w
    exact (measure_mono incl).trans w
  have hp : factor (E n) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hn : factor (E n) ≠ ∞ := ENNReal.ofReal_ne_top
  have est : volume B ≤ factor (E n) * (σ Nᶜ / t) := by
    rw [Set.measure_eq_iInf_isOpen Nᶜ σ]
    simp only [ENNReal.iInf_div_of_ne ht hf, ENNReal.mul_iInf_of_ne hp hn, le_iInf_iff]
    exact bound
  simpa [hσ, B] using est

theorem singular_decay (_mN : MeasurableSet N) (zN : volume N = 0) (hσ : σ Nᶜ = 0) :
    ∀ᵐ x ∂volume, Tendsto (fun r : ℝ => σ (ball x r) / volume (ball x r))
      (𝓝[>] 0) (𝓝 0) := by
  let t (m : ℕ) := ((m+1 : ℕ) : ℝ≥0∞)⁻¹
  have ht : Tendsto t atTop (𝓝 0) :=
    ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
  have ae (m : ℕ) : ∀ᵐ x ∂volume, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      σ (ball x r) / volume (ball x r) ≤ t m := by
    have h := level_null σ hσ (t := t m) (by simp [t]) (by simp [t])
    rw [ae_iff]
    refine measure_mono_null (t := N ∪ _) ?_ (measure_union_null zN h)
    intro x hx
    by_cases hN : x ∈ N
    · exact Or.inl hN
    · refine Or.inr ⟨hN, ?_⟩
      simpa only [mem_ofPred_eq, not_eventually, not_le] using hx
  filter_upwards [ae_all_iff.mpr ae] with x hx
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε he
  obtain ⟨m,hm⟩ := (ENNReal.tendsto_nhds_zero.mp ht ε he).exists
  exact (hx m).mono fun _ h => h.trans hm

open scoped NNReal
open Decomposition
open Arche.Lessons.LebesgueMeasure.Differentiation

private lemma weight (d : ℕ) :
    ∃ w : E d → ℝ, Continuous w ∧ (∀ x, 0 < w x) ∧ Integrable w ∧ ∫ x, w x = 1 := by
  let g : E d → ℝ := fun x => Real.exp (-(‖x‖ ^ 2))
  have hg : Continuous g := by unfold g; fun_prop
  have ig : Integrable g := by
    have H := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (b := 1) (by simp) 0 (0 : E d)).norm
    refine H.congr (Eventually.of_forall fun x => ?_)
    change ‖Complex.exp _‖ = Real.exp (-(‖x‖ ^ 2))
    rw [Complex.norm_exp, zero_mul, add_zero, neg_one_mul, Complex.neg_re,
      ← Complex.ofReal_pow, Complex.ofReal_re]
  have hp := integral_pos_of_integrable_nonneg_ne_zero hg ig
    (fun x => (Real.exp_pos _).le) (x := 0) (Real.exp_pos _).ne'
  exact ⟨fun x => g x / ∫ y, g y, hg.div_const _, fun x => div_pos (Real.exp_pos _) hp,
    ig.div_const _, by rw [integral_div, div_self hp.ne']⟩

theorem derivative (ν : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure ν] :
    ∃ N h, Splits volume ν N h ∧ ∀ᵐ x ∂volume,
      Tendsto (fun r : ℝ => ν.real (ball x r) / volume.real (ball x r))
        (𝓝[>] 0) (𝓝 (h x : ℝ)) := by
  obtain ⟨w, cw, pw, iw, _⟩ := weight n
  let W := fun x => ENNReal.ofReal (w x)
  let μ := volume.withDensity W
  have mw : Measurable W := cw.measurable.ennreal_ofReal
  have : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal iw.hasFiniteIntegral
  obtain ⟨N, k, ⟨mN, zn, mk, eq⟩, _⟩ := decompose μ ν
  have zN : volume N = 0 := by
    have z := (withDensity_apply_eq_zero mw).mp zn
    have e : {x | W x ≠ 0} = univ := eq_univ_of_forall fun x => (ENNReal.ofReal_pos.mpr (pw x)).ne'
    rwa [e, univ_inter] at z
  let h := fun x => (w x).toNNReal * k x
  have mh : Measurable h := cw.measurable.real_toNNReal.mul mk
  let H := fun x => (h x : ℝ≥0∞)
  have mH : Measurable H := mh.coe_nnreal_ennreal
  have eq' (A) (mA : MeasurableSet A) : ν A = (∫⁻ x in A, H x) + ν (A ∩ N) := by
    rw [eq A mA, show μ = volume.withDensity W from rfl,
      setLIntegral_withDensity_eq_setLIntegral_mul volume mw mk.coe_nnreal_ennreal mA]
    simp [H, h, W, ENNReal.ofReal]
  refine ⟨N, h, ⟨mN, zN, mh, eq'⟩, ?_⟩
  have fin (A) (mA : MeasurableSet A) : (∫⁻ x in A, H x) ≠ ∞ := by
    exact ne_top_of_le_ne_top (measure_ne_top ν A) ((le_self_add).trans (eq' A mA).ge)
  have ih : Integrable (fun x => (H x).toReal) := by
    apply integrable_toReal_of_lintegral_ne_top mH.aemeasurable
    simpa using fin univ MeasurableSet.univ
  have hσ : ν.restrict N Nᶜ = 0 := by simp [Measure.restrict_apply' mN]
  filter_upwards [differentiation volume (fun _ _ => ih.integrableOn),
    singular_decay (ν.restrict N) mN zN hσ] with x hx hs
  have lim := hx.2.add ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hs)
  simp only [ENNReal.toReal_zero, add_zero] at lim
  change Tendsto _ _ (𝓝 (H x).toReal)
  refine lim.congr fun r => ?_
  simp only [Function.comp_apply, average_eq, smul_eq_mul, Measure.real_def,
    Measure.restrict_apply_univ, Measure.restrict_apply measurableSet_ball,
    ENNReal.toReal_div, eq' _ measurableSet_ball]
  rw [ENNReal.toReal_add (fin _ measurableSet_ball) (measure_ne_top _ _),
      integral_toReal (f := H) mH.aemeasurable (Eventually.of_forall fun _ => ENNReal.coe_lt_top)]
  ring

end Arche.Lessons.Astra.AnaDensityAnalysis1.Derivative
