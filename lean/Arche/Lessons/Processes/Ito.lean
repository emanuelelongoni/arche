import Arche.Lessons.Processes.ItoPaths
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
Certificate for `prob.processes.ito.proof`: the Itô integral. Steps 1 to 3 are in
`SimpleIntegral`, `ItoExtension` and `ItoProcesses`. Step 4 is in `ItoPaths` for simple processes
and here in general.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace Arche.Lessons.Processes.Ito
open Brownian.Shared Brownian.StoppingTimes SimpleIntegral ItoExtension ItoProcesses ItoPaths

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

/-! ### The product `H 1_{[0,t]}` -/

theorem measurableSet_until (t : ℝ≥0) : MeasurableSet {z : ℝ × Ω | z.1 ≤ t} :=
  _root_.measurableSet_le measurable_fst measurable_const

/-- `H 1_{[0,t]}` in `L²([0,T] × Ω)`. -/
noncomputable def cutLp (t : ℝ≥0) (f : Lp ℝ 2 (space T P)) : Lp ℝ 2 (space T P) :=
  ((Lp.memLp f).indicator (measurableSet_until t).nullMeasurableSet).toLp

theorem cutLp_ae (t : ℝ≥0) (f : Lp ℝ 2 (space T P)) :
    cutLp t f =ᵐ[space T P] {z : ℝ × Ω | z.1 ≤ t}.indicator f := MemLp.coeFn_toLp _

theorem continuous_cutLp (t : ℝ≥0) :
    Continuous (cutLp t : Lp ℝ 2 (space T P) → Lp ℝ 2 (space T P)) := by
  refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun f g => ?_)
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [cutLp_ae t f, cutLp_ae t g, Lp.coeFn_sub f g,
    Lp.coeFn_sub (cutLp t f) (cutLp t g)] with z h1 h2 h3 h4
  rw [h4, h3, Pi.sub_apply, Pi.sub_apply, h1, h2]
  by_cases hz : z ∈ {z : ℝ × Ω | z.1 ≤ t} <;> simp [hz]

theorem cutLp_simple (h : IsBrownian B P) {H K : Simple B P T} {t : ℝ≥0}
    (e : ∀ z, K.fn z = {z : ℝ × Ω | z.1 ≤ t}.indicator H.fn z) :
    cutLp t (cls h H).1 = (cls h K).1 := by
  refine Lp.ext ?_
  filter_upwards [cutLp_ae t (cls h H).1, (H.memLp_fn h).coeFn_toLp, (K.memLp_fn h).coeFn_toLp]
    with z h1 h2 h3
  refine h1.trans (Eq.trans ?_ ((e z).symm.trans h3.symm))
  by_cases hz : z ∈ {z : ℝ × Ω | z.1 ≤ t}
  · rw [indicator_of_mem hz, indicator_of_mem hz]; exact h2
  · rw [indicator_of_notMem hz, indicator_of_notMem hz]

/-- `H 1_{[0,t]}` is in `𝓗`, by approximation with simple processes. -/
theorem cutLp_mem (h : IsBrownian B P) {t : ℝ≥0} (ht : t ≤ T) (f : closed B P T) :
    cutLp t f.1 ∈ closed B P T := by
  have cl : IsClosed (closed B P T : Set (Lp ℝ 2 (space T P))) :=
    (simples B P T).isClosed_topologicalClosure
  refine (denseRange_cls h).induction_on (p := fun f : closed B P T => cutLp t f.1 ∈ closed B P T) f
    (cl.preimage ((continuous_cutLp t).comp continuous_subtypeVal)) fun H => ?_
  obtain ⟨K, -, hK⟩ := cut_simple H ht
  rw [cutLp_simple h hK]
  exact (cls h K).2

/-- `H 1_{[0,t]}` as an element of `𝓗`, for `t ≤ T`. -/
noncomputable def cut (h : IsBrownian B P) (t : ℝ≥0) (f : closed B P T) : closed B P T :=
  ⟨cutLp (min t T) f.1, cutLp_mem h (min_le_right _ _) f⟩

theorem cut_ae (h : IsBrownian B P) (t : ℝ≥0) (f : closed B P T) :
    (cut h t f).1 =ᵐ[space T P] {z : ℝ × Ω | z.1 ≤ t}.indicator f.1 := by
  have := h.isProbabilityMeasure
  filter_upwards [cutLp_ae (min t T) f.1, ae_mem] with z h1 h2
  refine h1.trans ?_
  have : z ∈ {z : ℝ × Ω | z.1 ≤ (min t T : ℝ≥0)} ↔ z ∈ {z : ℝ × Ω | z.1 ≤ t} := by
    simp [h2.2]
  by_cases hz : z ∈ {z : ℝ × Ω | z.1 ≤ t}
  · rw [indicator_of_mem hz, indicator_of_mem (this.2 hz)]
  · rw [indicator_of_notMem hz, indicator_of_notMem (fun a => hz (this.1 a))]

theorem continuous_cut (h : IsBrownian B P) (t : ℝ≥0) :
    Continuous (cut h t : closed B P T → closed B P T) :=
  ((continuous_cutLp _).comp continuous_subtypeVal).subtype_mk _

/-- For simple processes the integral of `H 1_{[0,t]}` is the sum `M_t`. -/
theorem integral_cut (h : IsBrownian B P) (t : ℝ≥0) (H : Simple B P T) :
    integral h T (cut h t (cls h H)) =ᵐ[P] path H t := by
  obtain ⟨K, hK, hK'⟩ := cut_simple H (min_le_right t T)
  have : cut h t (cls h H) = cls h K := Subtype.ext (cutLp_simple h hK')
  rw [this, integral_cls]
  refine (K.memLp_int h).coeFn_toLp.trans (ae_of_all _ fun ω => (hK ω).trans ?_)
  rcases le_total t T with ht | ht
  · rw [min_eq_left ht]
  · rw [min_eq_right ht, path_last H le_rfl, path_last H ht]

/-! ### Step 4: the martingale property -/

/-- `E(M_t | F_s) = M_s`: the conditional mean is continuous on `L²`. -/
theorem martingale (h : IsBrownian B P) {s t : ℝ≥0} (hst : s ≤ t) (ht : t ≤ T)
    (f : closed B P T) : P[integral h T (cut h t f) | known B P s] =ᵐ[P]
      integral h T (cut h s f) := by
  have := h.isProbabilityMeasure
  have hm := known_le h s
  have key (g : Lp ℝ 2 P) : (condExpL2 ℝ ℝ hm g : Lp ℝ 2 P) =ᵐ[P] P[g | known B P s] := by
    have := (Lp.memLp g).condExpL2_ae_eq_condExp (𝕜 := ℝ) hm
    rwa [Lp.toLp_coeFn] at this
  have c (u : ℝ≥0) : Continuous fun f : closed B P T => integral h T (cut h u f) :=
    (integral h T).continuous.comp (continuous_cut h u)
  have e : (condExpL2 ℝ ℝ hm (integral h T (cut h t f)) : Lp ℝ 2 P) =
      integral h T (cut h s f) := by
    refine (denseRange_cls h).induction_on (p := fun f : closed B P T =>
      (condExpL2 ℝ ℝ hm (integral h T (cut h t f)) : Lp ℝ 2 P) = integral h T (cut h s f)) f
      (isClosed_eq (continuous_subtypeVal.comp
        ((condExpL2 ℝ ℝ hm).continuous.comp (c t))) (c s)) fun H => Lp.ext ?_
    exact (key _).trans ((condExp_congr_ae (integral_cut h t H)).trans
      ((martingale_simple h H hst ht).trans (integral_cut h s H).symm))
  rw [← e]
  exact (key _).symm

/-! ### Step 4: continuous paths -/

/-- The largest difference of the paths of two simple processes. -/
theorem difference (h : IsBrownian B P) (hc : ∀ ω, Continuous fun t => B t ω)
    (H K : Simple B P T) :
    ∃ R : Ω → ℝ≥0∞, Measurable R ∧
      (∀ ω t, ENNReal.ofReal ((path K t ω - path H t ω) ^ 2) ≤ R ω) ∧
      ∫⁻ ω, R ω ∂P ≤ 4 * ENNReal.ofReal (‖cls h K - cls h H‖ ^ 2) := by
  obtain ⟨L, hL⟩ := combine (-1) H K
  obtain ⟨R, m, h1, h2⟩ := all_times h hc L
  have e (t ω) : path L t ω = path K t ω - path H t ω := by
    simp only [path, hL]; ring
  refine ⟨R, m, fun ω t => e t ω ▸ h1 ω t, h2.trans_eq ?_⟩
  congr 2
  have : ‖cls h K - cls h H‖ = ‖(K.memLp_fn h).toLp - (H.memLp_fn h).toLp‖ := rfl
  rw [this, ← MemLp.toLp_sub, norm_sq_toLp, L.isometry h]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [Pi.sub_apply, K.fn_eq, H.fn_eq, L.fn_eq, hL]; ring

/-- The `M_t` can be chosen such that all paths are continuous. -/
theorem continuous_version (h : IsBrownian B P) (hc : ∀ ω, Continuous fun t => B t ω)
    (f : closed B P T) : ∃ M : ℝ≥0 → Ω → ℝ, (∀ ω, Continuous fun t => M t ω) ∧
      ∀ t, M t =ᵐ[P] integral h T (cut h t f) := by
  classical
  have := h.isProbabilityMeasure
  -- simple `Hⁿ → H` with `‖Hⁿ - Hⁿ⁺¹‖ ≤ 4⁻ⁿ`
  have ex (n : ℕ) : ∃ H : Simple B P T, dist f (cls h H) < (1 / 4) ^ n / 2 :=
    (denseRange_cls h).exists_dist_lt f (by positivity)
  choose H hH using ex
  have hd (n : ℕ) : ‖cls h (H (n + 1)) - cls h (H n)‖ ≤ (1 / 4) ^ n := by
    rw [← dist_eq_norm]
    have h1 := hH n
    have h2 := hH (n + 1)
    have h3 := dist_triangle_left (cls h (H (n + 1))) (cls h (H n)) f
    rw [pow_succ] at h2
    have : (0 : ℝ) < (1 / 4) ^ n := by positivity
    linarith
  have lim : Tendsto (fun n => cls h (H n)) atTop (𝓝 f) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num))
    rw [dist_comm]
    have : (0 : ℝ) < (1 / 4) ^ n := by positivity
    linarith [hH n]
  choose R mR hR iR using fun n => difference h hc (H n) (H (n + 1))
  -- the sum of the numbers `4ⁿ sup_t |Mⁿ_t - Mⁿ⁺¹_t|²` has a finite mean
  have mS : Measurable fun ω => ∑' n, 4 ^ n * R n ω :=
    Measurable.tsum fun n => (mR n).const_mul _
  have fin : ∫⁻ ω, ∑' n, 4 ^ n * R n ω ∂P ≠ ∞ := by
    rw [lintegral_tsum fun n => ((mR n).const_mul _).aemeasurable]
    have b (n : ℕ) : ∫⁻ ω, 4 ^ n * R n ω ∂P ≤ ENNReal.ofReal (4 * (1 / 4) ^ n) := by
      rw [lintegral_const_mul _ (mR n)]
      calc (4 : ℝ≥0∞) ^ n * ∫⁻ ω, R n ω ∂P
          ≤ 4 ^ n * (4 * ENNReal.ofReal (((1 / 4) ^ n) ^ 2)) := by
            gcongr
            refine (iR n).trans ?_
            gcongr
            exact hd n
        _ = ENNReal.ofReal (4 * (1 / 4) ^ n) := by
            rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp, ← ENNReal.ofReal_pow (by norm_num),
              ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            have : (4 : ℝ) ^ n * (1 / 4) ^ n = 1 := by rw [← mul_pow]; norm_num
            linear_combination 4 * (1 / 4 : ℝ) ^ n * this
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum b)
    exact ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 4).tsum_ofReal_ne_top
  have good : ∀ᵐ ω ∂P, ∑' n, 4 ^ n * R n ω < ∞ := ae_lt_top mS fin
  -- on the good event the paths converge uniformly
  have bound (ω) (hω : ∑' n, 4 ^ n * R n ω < ∞) (n : ℕ) (t : ℝ≥0) :
      ‖path (H (n + 1)) t ω - path (H n) t ω‖ ≤
        √(∑' n, 4 ^ n * R n ω).toReal * (1 / 2) ^ n := by
    have h1 : ENNReal.ofReal (4 ^ n * (path (H (n + 1)) t ω - path (H n) t ω) ^ 2) ≤
        ∑' n, 4 ^ n * R n ω := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num)]
      refine le_trans ?_ (le_tsum _ n)
      simp only [ENNReal.ofReal_ofNat]
      gcongr
      exact hR n ω t
    have h2 := (ENNReal.ofReal_le_iff_le_toReal hω.ne).1 h1
    have h3 : |2 ^ n * (path (H (n + 1)) t ω - path (H n) t ω)| ≤
        √(∑' n, 4 ^ n * R n ω).toReal := by
      refine Real.abs_le_sqrt ?_
      rwa [mul_pow, ← pow_mul, mul_comm n, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
    rw [abs_mul, abs_of_pos (by positivity)] at h3
    rw [Real.norm_eq_abs, one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity),
      mul_comm]
    exact h3
  have sm (c : ℝ) : Summable fun n : ℕ => c * (1 / 2) ^ n :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left c
  refine ⟨fun t ω => if ∑' n, 4 ^ n * R n ω < ∞ then
    path (H 0) t ω + ∑' n, (path (H (n + 1)) t ω - path (H n) t ω) else 0, fun ω => ?_, fun t => ?_⟩
  · by_cases hω : ∑' n, 4 ^ n * R n ω < ∞
    · simp only [hω, ite_true]
      exact (continuous_path hc _ ω).add (continuous_tsum
        (fun n => (continuous_path hc _ ω).sub (continuous_path hc _ ω)) (sm _) (bound ω hω))
    · simp only [hω, ite_false]
      exact continuous_const
  · -- for each `t` the limit is almost surely `M_t`
    have l1 : ∀ᵐ ω ∂P, Tendsto (fun n => path (H n) t ω) atTop (𝓝
        (if ∑' n, 4 ^ n * R n ω < ∞ then
          path (H 0) t ω + ∑' n, (path (H (n + 1)) t ω - path (H n) t ω) else 0)) := by
      filter_upwards [good] with ω hω
      rw [ite_eq_left hω]
      have s : Summable fun n => path (H (n + 1)) t ω - path (H n) t ω :=
        .of_norm_bounded (sm _) fun n => bound ω hω n t
      have := s.hasSum.tendsto_sum_nat.const_add (path (H 0) t ω)
      refine this.congr fun n => ?_
      rw [Finset.sum_range_sub (fun n => path (H n) t ω)]; ring
    have l2 : TendstoInMeasure P (fun n => path (H n) t) atTop (integral h T (cut h t f)) := by
      have := tendstoInMeasure_of_tendsto_Lp
        ((((integral h T).continuous.comp (continuous_cut h t)).tendsto f).comp lim)
      exact this.congr_left fun n => integral_cut h t (H n)
    exact tendstoInMeasure_ae_unique (tendstoInMeasure_of_tendsto_ae (fun n =>
      ((measurable_path (H n) t).mono (known_le h t) le_rfl).aestronglyMeasurable) l1) l2

/-- **Certificate for `prob.processes.ito.proof`.** For a Brownian motion with continuous paths let
`F_t = known B P t` be the `σ`-algebra generated by the `B_s`, `s ≤ t`, and the events of
probability `0`, and let `𝓗 = closed B P T` be the closure of the simple processes in
`L²([0,T] × Ω)`.

(a) There is exactly one linear map `J : 𝓗 → L²(Ω)` with the values `∑ ξ_i (B_{t_{i+1}} - B_{t_i})`
for simple processes and with the isometry; its values have the mean `0`.
(b) Every bounded process with continuous paths for which `H_t` is measurable for `F_t` is in `𝓗`.
(c) `H 1_{[0,t]}` is in `𝓗`, `E(M_t | F_s) = M_s` for `M_t = J(H 1_{[0,t]})`, and there is a version
of the `M_t` for which all paths are continuous. -/
theorem ito (h : IsBrownian B P) (hc : ∀ ω, Continuous fun t => B t ω) (hT : 0 < T) :
    ∃ J : closed B P T →ₗ[ℝ] Lp ℝ 2 P,
      ((∀ H : Simple B P T, J (cls h H) =ᵐ[P] H.int) ∧
        ∀ f : closed B P T, ∫ ω, J f ω ^ 2 ∂P = ∫ z, f.1 z ^ 2 ∂space T P) ∧
      (∀ J' : closed B P T →ₗ[ℝ] Lp ℝ 2 P, (∀ H : Simple B P T, J' (cls h H) =ᵐ[P] H.int) →
        (∀ f : closed B P T, ∫ ω, J' f ω ^ 2 ∂P = ∫ z, f.1 z ^ 2 ∂space T P) → J' = J) ∧
      (∀ f, ∫ ω, J f ω ∂P = 0) ∧
      (∀ H : ℝ≥0 → Ω → ℝ, IsAdapted B P T H →
        ∃ f : closed B P T, f.1 =ᵐ[space T P] fun z => H z.1.toNNReal z.2) ∧
      ∀ f : closed B P T, ∃ g : ℝ≥0 → closed B P T,
        (∀ t, (g t).1 =ᵐ[space T P] {z : ℝ × Ω | z.1 ≤ t}.indicator f.1) ∧
        (∀ s t, s ≤ t → t ≤ T → P[J (g t) | known B P s] =ᵐ[P] J (g s)) ∧
        ∃ M : ℝ≥0 → Ω → ℝ, (∀ ω, Continuous fun t => M t ω) ∧ ∀ t ≤ T, M t =ᵐ[P] J (g t) := by
  have cls_ae (H : Simple B P T) : integral h T (cls h H) =ᵐ[P] H.int := by
    rw [integral_cls]; exact (H.memLp_int h).coeFn_toLp
  refine ⟨(integral h T).toLinearMap, ⟨cls_ae, fun f => ?_⟩, fun J' h1 h2 => ?_,
    mean_integral h, fun H hH => ⟨⟨_, process_mem h hT hH⟩, (memLp_process h hT hH).coeFn_toLp⟩,
    fun f => ⟨fun t => cut h t f, fun t => cut_ae h t f, fun s t hst ht => martingale h hst ht f,
      ?_⟩⟩
  · have := (integral h T).norm_map f
    rw [← norm_sq, ← norm_sq]
    exact congrArg (· ^ 2) this
  · exact integral_unique h J' (fun H => Lp.ext ((h1 H).trans (H.memLp_int h).coeFn_toLp.symm)) h2
  · obtain ⟨M, hM, hM'⟩ := continuous_version h hc f
    exact ⟨M, hM, fun t _ => hM' t⟩

end Arche.Lessons.Processes.Ito
