import Mathlib
import Arche.Lessons.LimitTheorems.Weak
import Arche.Lessons.LimitTheorems.Helly
/-!
The limit of measures whose moments converge. It is Step 3 of `ana.orthogonal.favard.proof`, stated
for convergent and not only for eventually constant moments, since `ana.orthogonal.hamburger.proof`
uses the same argument.
-/
open MeasureTheory ProbabilityTheory Filter Set Topology
noncomputable section
namespace Arche.Lessons.Orthogonal.MomentLimit
open LimitTheorems

/-- The function `x`, continued with constant values outside `[-c,c]`. -/
def cut (c x : ℝ) : ℝ := max (-c) (min c x)

lemma cut_cont (c : ℝ) : Continuous (cut c) := by unfold cut; fun_prop

lemma cut_of_le {c x : ℝ} (h : |x| ≤ c) : cut c x = x := by
  obtain ⟨h1, h2⟩ := abs_le.mp h
  rw [cut, min_eq_right h2, max_eq_right h1]

lemma cut_abs {c : ℝ} (hc : 0 ≤ c) (x : ℝ) : |cut c x| = min c |x| := by
  unfold cut
  rcases le_total |x| c with h | h
  · obtain ⟨h1, h2⟩ := abs_le.mp h
    rw [min_eq_right h2, max_eq_right h1, min_eq_right h]
  · rw [min_eq_left h]
    rcases abs_cases x with ⟨e, _⟩ | ⟨e, _⟩
    · rw [min_eq_left (by linarith), max_eq_right (by linarith), abs_of_nonneg hc]
    · rw [min_eq_right (by linarith), max_eq_left (by linarith), abs_neg, abs_of_nonneg hc]

/-- `|x^k - g_c(x)| ≤ 2 x^{2k} / c^k`. -/
lemma cut_error {c : ℝ} (hc : 0 < c) (k : ℕ) (x : ℝ) :
    |x^k - cut c x^k| ≤ 2/c^k * x^(2*k) := by
  have e : x^(2*k) = |x|^k * |x|^k := by rw [← pow_add, ← two_mul, pow_mul, pow_mul, sq_abs]
  rw [e]
  rcases le_or_gt |x| c with h | h
  · rw [cut_of_le h, sub_self, abs_zero]; positivity
  have a1 : |cut c x|^k ≤ |x|^k := by
    rw [cut_abs hc.le]; exact pow_le_pow_left₀ (by positivity) (min_le_right _ _) k
  have a2 : c^k ≤ |x|^k := pow_le_pow_left₀ hc.le h.le k
  calc |x^k - cut c x^k| ≤ |x^k| + |cut c x^k| := abs_sub _ _
    _ ≤ 2*|x|^k := by rw [abs_pow, abs_pow]; linarith
    _ = 2/c^k * (c^k * |x|^k) := by field_simp
    _ ≤ 2/c^k * (|x|^k * |x|^k) := by gcongr

lemma cut_bound {c : ℝ} (hc : 0 ≤ c) (k : ℕ) (x : ℝ) : ‖cut c x^k‖ ≤ c^k := by
  rw [norm_pow, Real.norm_eq_abs, cut_abs hc]
  exact pow_le_pow_left₀ (by positivity) (min_le_left _ _) k

variable (μ : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (μ n)]

/-- `μ(|x| > c) ≤ C/c²`, so bounded second moments make the sequence tight. -/
lemma tight (hint : ∀ n k, Integrable (fun x : ℝ => x^k) (μ n)) {K : ℝ}
    (hK : ∀ n, (∫ x, x^2 ∂μ n) ≤ K) (ε : ℝ) (he : 0 < ε) :
    ∃ c, ∀ n, (μ n).real {x | c < |x|} ≤ ε := by
  have K0 : 0 ≤ K := (integral_nonneg fun x => sq_nonneg x).trans (hK 0)
  let c := Real.sqrt (K/ε) + 1
  have c0 : 0 < c := by unfold c; positivity
  have cK : K ≤ ε * c^2 := by
    have := Real.sq_sqrt (show 0 ≤ K/ε by positivity)
    have h : K/ε ≤ c^2 := by unfold c; nlinarith [Real.sqrt_nonneg (K/ε)]
    rwa [div_le_iff₀' he] at h
  refine ⟨c, fun n => ?_⟩
  have m := mul_meas_ge_le_integral_of_nonneg (μ := μ n)
    (Eventually.of_forall fun x : ℝ => sq_nonneg x) (hint n 2) (c^2)
  have sub : (μ n).real {x | c < |x|} ≤ (μ n).real {x : ℝ | c^2 ≤ x^2} :=
    measureReal_mono fun x (hx : c < |x|) => by
      change c^2 ≤ x^2
      rw [← sq_abs x]; exact pow_le_pow_left₀ c0.le hx.le 2
  have : c^2 * (μ n).real {x | c < |x|} ≤ c^2 * ε := by
    calc _ ≤ c^2 * (μ n).real {x : ℝ | c^2 ≤ x^2} := by gcongr
      _ ≤ K := m.trans (hK n)
      _ ≤ _ := by linarith
  exact le_of_mul_le_mul_left this (by positivity)

/-- The bound of the even moments passes to the limit: `x^{2k}` is the increasing limit of continuous
functions that are constant far out. -/
lemma even_bound {ν : Measure ℝ} [IsProbabilityMeasure ν] (T : Weak.Tests μ ν Continuous)
    (hint : ∀ n k, Integrable (fun x : ℝ => x^k) (μ n)) (k : ℕ) {K : ℝ}
    (hK : ∀ n, (∫ x, x^(2*k) ∂μ n) ≤ K) :
    Integrable (fun x : ℝ => x^(2*k)) ν ∧ (∫ x, x^(2*k) ∂ν) ≤ K := by
  have nn (y : ℝ) : 0 ≤ y^(2*k) := by rw [pow_mul]; positivity
  have even (y : ℝ) : y^(2*k) = |y|^(2*k) := by rw [pow_mul, pow_mul, sq_abs]
  have K0 : 0 ≤ K := (integral_nonneg fun x => nn x).trans (hK 0)
  have int (c : ℝ) (hc : 0 ≤ c) (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
      Integrable (fun x => cut c x^(2*k)) ρ :=
    Integrable.of_bound ((cut_cont c).pow _).aestronglyMeasurable (c^(2*k))
      (Eventually.of_forall fun x => cut_bound hc _ x)
  have trunc (j : ℕ) : (∫ x, cut j x^(2*k) ∂ν) ≤ K := by
    refine le_of_tendsto (T (fun x => cut j x^(2*k)) ((cut_cont _).pow _)
      ⟨_, cut_bound (Nat.cast_nonneg j) _⟩) (Eventually.of_forall fun n => ?_)
    refine (integral_mono (int j (Nat.cast_nonneg j) (μ n)) (hint n _) fun x => ?_).trans (hK n)
    change cut j x^(2*k) ≤ x^(2*k)
    rw [even, even x, cut_abs (Nat.cast_nonneg j)]
    exact pow_le_pow_left₀ (by positivity) (min_le_right _ _) _
  have lim := lintegral_tendsto_of_tendsto_of_monotone (μ := ν)
    (f := fun (j : ℕ) x => ENNReal.ofReal (cut j x^(2*k)))
    (F := fun x => ENNReal.ofReal (x^(2*k)))
    (fun j => ((cut_cont _).pow _).measurable.ennreal_ofReal.aemeasurable)
    (Eventually.of_forall fun x i j hij => by
      apply ENNReal.ofReal_le_ofReal
      rw [even, even (cut j x), cut_abs (Nat.cast_nonneg _), cut_abs (Nat.cast_nonneg _)]
      exact pow_le_pow_left₀ (by positivity) (min_le_min_right _ (by exact_mod_cast hij)) _)
    (Eventually.of_forall fun x => by
      apply tendsto_const_nhds.congr'
      obtain ⟨N, hN⟩ := exists_nat_ge |x|
      filter_upwards [eventually_ge_atTop N] with j hj
      rw [cut_of_le (hN.trans (by exact_mod_cast hj))])
  have bound : (∫⁻ x, ENNReal.ofReal (x^(2*k)) ∂ν) ≤ ENNReal.ofReal K := by
    refine le_of_tendsto lim (Eventually.of_forall fun j => ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal (int j (Nat.cast_nonneg j) ν)
      (Eventually.of_forall fun x => nn _)]
    exact ENNReal.ofReal_le_ofReal (trunc j)
  have I : Integrable (fun x : ℝ => x^(2*k)) ν := by
    refine ⟨(continuous_pow _).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => nn x)]
    exact bound.trans_lt ENNReal.ofReal_lt_top
  refine ⟨I, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal I (Eventually.of_forall fun x => nn x)] at bound
  exact (ENNReal.ofReal_le_ofReal_iff K0).mp bound

lemma truncation_error {ρ : Measure ℝ} [IsProbabilityMeasure ρ] {k : ℕ} {K c : ℝ} (hc : 0 < c)
    (i1 : Integrable (fun x : ℝ => x^k) ρ) (i2 : Integrable (fun x : ℝ => x^(2*k)) ρ)
    (hK : (∫ x, x^(2*k) ∂ρ) ≤ K) :
    |(∫ x, x^k ∂ρ) - ∫ x, cut c x^k ∂ρ| ≤ 2/c^k * K := by
  have i3 : Integrable (fun x => cut c x^k) ρ :=
    Integrable.of_bound ((cut_cont c).pow _).aestronglyMeasurable (c^k)
      (Eventually.of_forall fun x => cut_bound hc.le _ x)
  rw [← integral_sub i1 i3]
  refine (abs_integral_le_integral_abs).trans ?_
  refine (integral_mono (i1.sub i3).abs (i2.const_mul (2/c^k)) fun x => cut_error hc k x).trans ?_
  rw [integral_const_mul]
  gcongr

/-- Helly's theorem and convergence of the moments. -/
theorem moment_limit (hint : ∀ n k, Integrable (fun x : ℝ => x^k) (μ n)) (m : ℕ → ℝ)
    (hm : ∀ k, Tendsto (fun n => ∫ x, x^k ∂μ n) atTop (𝓝 (m k))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧
      Weak.Tests (fun n => μ (φ n)) ν Continuous ∧
      ∀ k, Integrable (fun x : ℝ => x^k) ν ∧ (∫ x, x^k ∂ν) = m k := by
  have bdd (k : ℕ) : ∃ K, ∀ n, (∫ x, x^k ∂μ n) ≤ K := by
    obtain ⟨K, hK⟩ := (hm k).bddAbove_range
    exact ⟨K, fun n => hK ⟨n, rfl⟩⟩
  obtain ⟨K2, hK2⟩ := bdd 2
  obtain ⟨φ, hφ, X, hX, conv⟩ := Helly.selection μ (tight μ hint hK2)
  let ν := Helly.uniform.map X
  have pr : IsProbabilityMeasure ν :=
    ⟨by unfold ν; rw [Measure.map_apply hX MeasurableSet.univ]; simp⟩
  have T : Weak.Tests (fun n => μ (φ n)) ν Continuous := Weak.toTests _ ν conv
  refine ⟨φ, hφ, ν, pr, T, fun k => ?_⟩
  obtain ⟨K, hK⟩ := bdd (2*k)
  obtain ⟨I2, B2⟩ := even_bound (fun n => μ (φ n)) T (fun n => hint (φ n)) k (fun n => hK (φ n))
  have I1 : Integrable (fun x : ℝ => x^k) ν := by
    refine ((integrable_const (1:ℝ)).add I2).mono' (continuous_pow _).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    change ‖x^k‖ ≤ 1 + x^(2*k)
    rw [mul_comm 2 k, pow_mul, Real.norm_eq_abs, ← sq_abs (x^k)]
    nlinarith [sq_nonneg (|x^k| - 1), abs_nonneg (x^k)]
  refine ⟨I1, ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine tendsto_nhds_unique ?_ (hm 0)
    simp
  have est (c : ℝ) (hc : 0 < c) : |(∫ x, x^k ∂ν) - m k| ≤ 2/c^k*K + 2/c^k*K := by
    have l : |m k - ∫ x, cut c x^k ∂ν| ≤ 2/c^k*K := by
      refine le_of_tendsto (((hm k).comp hφ.tendsto_atTop).sub
        (T (fun x => cut c x^k) ((cut_cont c).pow _) ⟨_, cut_bound hc.le k⟩)).abs
        (Eventually.of_forall fun n => ?_)
      exact truncation_error hc (hint _ _) (hint _ _) (hK _)
    calc _ ≤ |(∫ x, x^k ∂ν) - ∫ x, cut c x^k ∂ν| + |(∫ x, cut c x^k ∂ν) - m k| := abs_sub_le _ _ _
      _ ≤ _ := add_le_add (truncation_error hc I1 I2 B2) (by rwa [abs_sub_comm])
  have z : Tendsto (fun c : ℝ => 2/c^k*K + 2/c^k*K) atTop (𝓝 0) := by
    have t : Tendsto (fun c : ℝ => 2/c^k*K) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop hk.ne').const_div_atTop (2:ℝ)).mul_const K
    simpa using t.add t
  have := ge_of_tendsto z ((eventually_gt_atTop 0).mono est)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp this)

/-- Full mass on a closed interval passes to the limit. -/
theorem interval_limit {ν : Measure ℝ} [IsProbabilityMeasure ν] (T : Weak.Tests μ ν Continuous)
    {a b : ℝ} (h : ∀ n, μ n (Icc a b) = 1) : ν (Icc a b) = 1 := by
  let g (x : ℝ) : ℝ := min 1 (max (a-x) 0 + max (x-b) 0)
  have cg : Continuous g := by unfold g; fun_prop
  have g0 (x : ℝ) : 0 ≤ g x := by unfold g; positivity
  have g1 (x : ℝ) : ‖g x‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (g0 x)]; exact min_le_left _ _
  have gz (x : ℝ) : g x = 0 ↔ x ∈ Icc a b := by
    constructor
    · intro e
      unfold g at e
      have : max (a-x) 0 + max (x-b) 0 = 0 := by
        rcases min_choice (1:ℝ) (max (a-x) 0 + max (x-b) 0) with h | h
        · rw [h] at e; norm_num at e
        · rwa [h] at e
      constructor <;> linarith [le_max_left (a-x) 0, le_max_left (x-b) 0, le_max_right (a-x) 0,
        le_max_right (x-b) 0]
    · intro hx
      unfold g
      rw [max_eq_right (by linarith [hx.1]), max_eq_right (by linarith [hx.2])]; simp
  have ez (n : ℕ) : (∫ x, g x ∂μ n) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [(prob_compl_eq_zero_iff measurableSet_Icc).mpr (h n) |> compl_mem_ae_iff.mpr]
      with x hx
    exact (gz x).2 (by simpa using hx)
  have e0 : (∫ x, g x ∂ν) = 0 := by
    refine tendsto_nhds_unique (T g cg ⟨1, g1⟩) ?_
    simp [ez]
  have ae := (integral_eq_zero_iff_of_nonneg g0
    (Integrable.of_bound cg.aestronglyMeasurable 1 (Eventually.of_forall g1))).mp e0
  apply (prob_compl_eq_zero_iff measurableSet_Icc).mp
  refine measure_mono_null (fun x hx => ?_) ae
  exact fun h => hx ((gz x).1 h)

end Arche.Lessons.Orthogonal.MomentLimit
