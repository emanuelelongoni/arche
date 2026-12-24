import Arche.Lessons.ProbDonsker.Embedding
import Mathlib.Probability.StrongLaw
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! The rescaled walk, `prob.donsker.path`, and Donsker's theorem. -/

open MeasureTheory ProbabilityTheory Filter Set Topology unitInterval
open scoped NNReal ENNReal
noncomputable section
namespace Arche.Lessons.ProbDonsker.Donsker
open Shared

/-- It rises from `0` at `k` to `1` at `k+1`. -/
def ramp (k : ℕ) (x : ℝ) : ℝ := max 0 (min 1 (x - k))

/-- The path with the values `s k / √n` at the points `k/n`, linear in between. -/
def polygon (n : ℕ) (s : ℕ → ℝ) : C(I, ℝ) :=
  ⟨fun t => (√n)⁻¹ * (s 0 + ∑ k ∈ Finset.range n, (s (k + 1) - s k) * ramp k (n * t)), by
    unfold ramp; fun_prop⟩

lemma sum_ramp (s : ℕ → ℝ) {k n : ℕ} (hk : k < n) {x : ℝ} (h1 : k ≤ x) (h2 : x ≤ k + 1) :
    s 0 + ∑ j ∈ Finset.range n, (s (j + 1) - s j) * ramp j x
      = s k + (x - k) * (s (k + 1) - s k) := by
  have h3 : ∀ m, k + 1 ≤ m → ∑ j ∈ Finset.range m, (s (j + 1) - s j) * ramp j x
      = s k - s 0 + (x - k) * (s (k + 1) - s k) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      rw [Finset.sum_range_succ, ← Finset.sum_range_sub]
      congr 1
      · refine Finset.sum_congr rfl fun j hj => ?_
        have : (j : ℝ) + 1 ≤ k := by exact_mod_cast Finset.mem_range.1 hj
        rw [ramp, min_eq_left (by linarith), max_eq_right zero_le_one, mul_one]
      · rw [ramp, min_eq_right (by linarith), max_eq_right (by linarith), mul_comm]
    | succ m hm ih =>
      have : (k : ℝ) + 1 ≤ m := by exact_mod_cast hm
      rw [Finset.sum_range_succ, ih, ramp, min_eq_right (by linarith),
        max_eq_left (by linarith), mul_zero, add_zero]
  rw [h3 n hk]; ring

/-- `polygon` is linear on each interval `[k/n, (k+1)/n]`. -/
lemma polygon_linear (s : ℕ → ℝ) {k n : ℕ} (hk : k < n) {t : I} (h1 : k ≤ n * (t : ℝ))
    (h2 : n * (t : ℝ) ≤ k + 1) :
    polygon n s t = (1 - (n * t - k)) * ((√n)⁻¹ * s k) + (n * t - k) * ((√n)⁻¹ * s (k + 1)) := by
  change (√n)⁻¹ * _ = _
  rw [sum_ramp s hk h1 h2]; ring

/-- `polygon` has the value `s k / √n` at `k/n`. -/
lemma polygon_node (s : ℕ → ℝ) {k n : ℕ} (hn : 0 < n) (hk : k ≤ n) {t : I} (ht : (t : ℝ) = k / n) :
    polygon n s t = (√n)⁻¹ * s k := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have e : n * (t : ℝ) = k := by rw [ht]; field_simp
  rcases hk.lt_or_eq with h | h
  · rw [polygon_linear s h e.ge (by rw [e]; linarith), e]; ring
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    subst h
    have e' : ((m + 1 : ℕ) : ℝ) * (t : ℝ) = m + 1 := by rw [e]; push_cast; ring
    rw [polygon_linear s (Nat.lt_succ_self m) (by rw [e']; linarith) e'.le, e']; ring

/-- Each point of `[0,1]` lies in one of the intervals `[k/n, (k+1)/n]`. -/
lemma exists_piece {n : ℕ} (hn : 0 < n) (t : I) :
    ∃ k < n, (k : ℝ) ≤ n * t ∧ n * (t : ℝ) ≤ k + 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h0 : 0 ≤ n * (t : ℝ) := mul_nonneg hn'.le t.2.1
  rcases t.2.2.lt_or_eq with h | h
  · refine ⟨⌊n * (t : ℝ)⌋₊, ?_, Nat.floor_le h0, (Nat.lt_floor_add_one _).le⟩
    rw [Nat.floor_lt h0]
    nlinarith
  · refine ⟨n - 1, by omega, ?_, ?_⟩ <;> rw [h, Nat.cast_sub hn] <;> simp

/-- The rescaled walk `W_n` of the steps `x`. -/
def rescaled (n : ℕ) (x : ℕ → ℝ) : C(I, ℝ) := polygon n fun k => ∑ i ∈ Finset.range k, x i

lemma measurable_rescaled (n : ℕ) : Measurable (rescaled n) := by
  rw [ContinuousMap.measurable_iff_eval]
  intro t
  change Measurable (fun x : ℕ → ℝ => (√n)⁻¹ * ((∑ i ∈ Finset.range 0, x i)
    + ∑ k ∈ Finset.range n, ((∑ i ∈ Finset.range (k + 1), x i) - ∑ i ∈ Finset.range k, x i)
      * ramp k (n * t)))
  fun_prop

/-- The path on `[0,1]`. -/
def restr (w : Traj) : C(I, ℝ) := ⟨fun t => w (t : ℝ).toNNReal, by fun_prop⟩

lemma measurable_restr : Measurable restr := by
  rw [ContinuousMap.measurable_iff_eval]
  intro t
  exact ContinuousMap.measurable_eval _

/-- The modulus of continuity on `[0,2]` for `h` is at least `ε`. -/
def bad (ε h : ℝ) : Set Traj :=
  {w | ∃ s t : ℝ≥0, s ≤ 2 ∧ t ≤ 2 ∧ |(s : ℝ) - t| ≤ h ∧ ε ≤ |w s - w t|}

lemma measurableSet_bad (ε h : ℝ) : MeasurableSet (bad ε h) := by
  let K : Set (ℝ≥0 × ℝ≥0) := (Icc 0 2 ×ˢ Icc 0 2) ∩ {p | |(p.1 : ℝ) - p.2| ≤ h}
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le (by fun_prop) continuous_const)
  have : (bad ε h)ᶜ = {w : Traj | ∀ p ∈ K, |w p.1 - w p.2| < ε} := by
    ext w
    constructor
    · intro hw p hp
      by_contra hc
      exact hw ⟨p.1, p.2, hp.1.1.2, hp.1.2.2, hp.2, not_lt.1 hc⟩
    · rintro hw ⟨s, t, h1, h2, h3, h4⟩
      exact absurd (hw (s, t) ⟨⟨⟨zero_le, h1⟩, ⟨zero_le, h2⟩⟩, h3⟩) (not_lt.2 h4)
  refine MeasurableSet.of_compl ?_
  rw [this]
  refine (isOpen_iff_eventually.2 fun w hw => ?_).measurableSet
  refine hK.eventually_forall_of_forall_eventually
    (P := fun (w : Traj) (p : ℝ≥0 × ℝ≥0) => |w p.1 - w p.2| < ε) fun p hp => ?_
  have h1 : Continuous (fun z : Traj × (ℝ≥0 × ℝ≥0) => |z.1 z.2.1 - z.1 z.2.2|) := by fun_prop
  exact (h1.tendsto (w, p)).eventually_lt tendsto_const_nhds (hw p hp)

/-- Continuous paths are uniformly continuous on `[0,2]`, so `P(ω(B,h) ≥ ε) → 0`. -/
lemma bad_small {ε : ℝ} (hε : 0 < ε) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ h : ℝ, 0 < h ∧ h ≤ 1 ∧ wiener (bad ε h) < η := by
  let A : ℕ → Set Traj := fun m => bad ε (1 / (m + 1))
  have hanti : Antitone A := by
    rintro m m' hm w ⟨s, t, h1, h2, h3, h4⟩
    refine ⟨s, t, h1, h2, h3.trans ?_, h4⟩
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hm)
  have hempty : ⋂ m, A m = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun w hw => ?_
    have hu := (isCompact_Icc (a := (0 : ℝ≥0)) (b := 2)).uniformContinuousOn_of_continuous
      w.continuous.continuousOn
    obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1 hu ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
    obtain ⟨s, t, h1, h2, h3, h4⟩ := mem_iInter.1 hw m
    exact absurd (hu s ⟨zero_le, h1⟩ t ⟨zero_le, h2⟩ (h3.trans_lt hm)) (not_lt.2 h4)
  have hlim := tendsto_measure_iInter_atTop (μ := wiener) (s := A)
    (fun m => (measurableSet_bad ε (1 / (m + 1))).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  change Tendsto (wiener ∘ A) atTop (𝓝 (wiener (⋂ m, A m))) at hlim
  rw [hempty, measure_empty] at hlim
  obtain ⟨m, hm⟩ := (hlim.eventually (gt_mem_nhds hη)).exists
  refine ⟨1 / (m + 1), by positivity, ?_, hm⟩
  rw [div_le_one (by positivity)]
  linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

/-- Step 3 for one path: if the times `τ k / n` are close to `k / n`, then the polygon is close to
the path. -/
lemma close {n : ℕ} (hn : 0 < n) {w : Traj} {τ : ℕ → ℝ≥0} {δ h ε : ℝ} (hε : 0 < ε)
    (hδ : ∀ k ≤ n, |(τ k : ℝ) / n - k / n| ≤ δ) (hh : δ + 1 / n ≤ h) (h1 : h ≤ 1)
    (hw : w ∉ bad ε h) {s : ℕ → ℝ} (hs : ∀ k ≤ n, (√n)⁻¹ * s k = w (τ k / n)) :
    dist (polygon n s) (restr w) < ε := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine (ContinuousMap.dist_lt_iff hε).2 fun t => ?_
  obtain ⟨k, hk, k1, k2⟩ := exists_piece hn t
  -- both times are in `[0,2]` and differ from `t` by at most `h`
  have key : ∀ j ≤ n, |(j : ℝ) / n - t| ≤ 1 / n → |w (τ j / n) - w (t : ℝ).toNNReal| < ε := by
    intro j hj hjt
    have e1 : |((τ j / n : ℝ≥0) : ℝ) - ((t : ℝ).toNNReal : ℝ)| ≤ h := by
      have := abs_sub_le ((τ j : ℝ) / n) (j / n) t
      rw [Real.coe_toNNReal _ t.2.1]
      push_cast
      linarith [hδ j hj]
    have e2 : ((t : ℝ).toNNReal : ℝ) ≤ 1 := by rw [Real.coe_toNNReal _ t.2.1]; exact t.2.2
    by_contra hc
    refine hw ⟨τ j / n, (t : ℝ).toNNReal, ?_, ?_, e1, not_lt.1 hc⟩
    · rw [← NNReal.coe_le_coe]
      have := (abs_le.1 e1).2
      change ((τ j / n : ℝ≥0) : ℝ) ≤ 2
      linarith
    · rw [← NNReal.coe_le_coe]
      exact e2.trans one_le_two
  have a1 : |(k : ℝ) / n - t| ≤ 1 / n := by
    rw [div_sub' hn'.ne', abs_div, abs_of_pos hn']
    gcongr
    rw [abs_le]; constructor <;> linarith
  have a2 : |((k + 1 : ℕ) : ℝ) / n - t| ≤ 1 / n := by
    rw [div_sub' hn'.ne', abs_div, abs_of_pos hn']
    gcongr
    push_cast
    rw [abs_le]; constructor <;> linarith
  have b1 := key k hk.le a1
  have b2 := key (k + 1) hk a2
  rw [polygon_linear s hk k1 k2, hs k hk.le, hs (k + 1) hk, Real.dist_eq]
  change |_ - w (t : ℝ).toNNReal| < ε
  set θ := n * (t : ℝ) - k with hθ
  have t0 : 0 ≤ θ := by linarith
  have t1 : θ ≤ 1 := by linarith
  -- the value of the polygon lies between the two values of the path
  rw [abs_lt] at b1 b2 ⊢
  constructor <;> rcases t0.lt_or_eq with h | h <;> [nlinarith; (rw [← h]; linarith); nlinarith; (rw [← h]; linarith)]

/-! Step 4: functions of paths. -/

variable (F : C(I, ℝ) → ℝ)

/-- `m_ε(w)`, the oscillation of `F` on the ball of radius `ε` around `w`. -/
def osc (ε : ℝ) (w : C(I, ℝ)) : ℝ≥0∞ :=
  ⨆ (a : C(I, ℝ)) (_ : dist a w < ε) (b : C(I, ℝ)) (_ : dist b w < ε), ENNReal.ofReal |F a - F b|

/-- The set of the `w` with `m_ε(w) > s` is open. -/
lemma measurable_osc (ε : ℝ) : Measurable (osc F ε) := by
  refine measurable_of_Ioi fun s => (isOpen_iff_eventually.2 fun w hw => ?_).measurableSet
  simp only [osc, mem_preimage, mem_Ioi, lt_iSup_iff] at hw ⊢
  obtain ⟨a, ha, b, hb, h⟩ := hw
  have h1 : Continuous fun z : C(I, ℝ) => dist a z := by fun_prop
  have h2 : Continuous fun z : C(I, ℝ) => dist b z := by fun_prop
  filter_upwards [(h1.tendsto w).eventually (gt_mem_nhds ha),
    (h2.tendsto w).eventually (gt_mem_nhds hb)] with z h3 h4 using ⟨a, h3, b, h4, h⟩

lemma osc_le {K : ℝ} (hK : ∀ w, |F w| ≤ K) (ε : ℝ) (w : C(I, ℝ)) :
    osc F ε w ≤ ENNReal.ofReal (2 * K) := by
  refine iSup₂_le fun a _ => iSup₂_le fun b _ => ENNReal.ofReal_le_ofReal ?_
  linarith [abs_sub (F a) (F b), hK a, hK b]

/-- `m_ε(w) → 0` if `F` is continuous at `w`. -/
lemma osc_tendsto {w : C(I, ℝ)} (h : ContinuousAt F w) :
    Tendsto (fun m : ℕ => osc F (1 / (m + 1)) w) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun η hη => ?_
  obtain ⟨r, hr, hr'⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r ≤ η := by
    rcases eq_or_ne η ∞ with rfl | hne
    · exact ⟨1, one_pos, le_top⟩
    · exact ⟨η.toReal, ENNReal.toReal_pos hη.ne' hne, by rw [ENNReal.ofReal_toReal hne]⟩
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 h (r / 2) (by positivity)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  filter_upwards [eventually_ge_atTop m] with j hj
  have hj' : (1 : ℝ) / (j + 1) < δ := lt_of_le_of_lt
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hj)) hm
  refine iSup₂_le fun a ha => iSup₂_le fun b hb => (ENNReal.ofReal_le_ofReal ?_).trans hr'
  have h1 := h (ha.trans hj')
  have h2 := h (hb.trans hj')
  rw [Real.dist_eq] at h1 h2
  have := abs_sub_le (F a) (F w) (F b)
  rw [abs_sub_comm (F w)] at this
  linarith

/-- Step 2 for one outcome: if `a k / k → 1`, then `max_{k ≤ n} |a k / n - k / n| → 0`. -/
def maxErr (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  (Finset.range (n + 1)).sup' ⟨0, by simp⟩ fun k => |a k / n - k / n|

lemma le_maxErr (a : ℕ → ℝ) {k n : ℕ} (hk : k ≤ n) : |a k / n - k / n| ≤ maxErr a n :=
  Finset.le_sup' (fun k : ℕ => |a k / n - k / n|) (Finset.mem_range.2 (Nat.lt_succ_of_le hk))

lemma maxErr_tendsto {a : ℕ → ℝ} (h : Tendsto (fun k => a k / k) atTop (𝓝 1)) :
    Tendsto (maxErr a) atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨m, hm⟩ := Metric.tendsto_atTop.1 h (ε / 2) (by positivity)
  set C := ∑ k ∈ Finset.range (m + 1), |a k - k| with hC
  obtain ⟨N, hN⟩ := exists_nat_gt (C / (ε / 2))
  refine ⟨N + 1, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnn : 0 ≤ maxErr a n := (abs_nonneg _).trans (le_maxErr a (Nat.zero_le n))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  refine lt_of_le_of_lt (Finset.sup'_le _ _ fun k hk => ?_) (half_lt_self hε)
  have hkn : (k : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  rw [← sub_div, abs_div, abs_of_pos hn0, div_le_iff₀ hn0]
  rcases lt_or_ge k (m + 1) with h1 | h1
  · have h2 : |a k - k| ≤ C := Finset.single_le_sum (f := fun k : ℕ => |a k - k|)
      (fun _ _ => abs_nonneg _) (Finset.mem_range.2 h1)
    have h3 : C ≤ ε / 2 * N := by
      rw [div_lt_iff₀ (by positivity)] at hN; linarith
    have h4 : (N : ℝ) ≤ n := by exact_mod_cast (show N ≤ n by omega)
    nlinarith
  · have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have h2 := (hm k (by omega)).le
    rw [Real.dist_eq, div_sub_one hk0.ne', abs_div, abs_of_pos hk0, div_le_iff₀ hk0] at h2
    nlinarith

section coupling

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {T : ℕ → Ω → ℝ≥0}

/-- The path of `B` as an element of the space of continuous functions. -/
def path (B : ℝ≥0 → Ω → ℝ) (hc : ∀ ω, Continuous (B · ω)) (ω : Ω) : Traj := ⟨fun t => B t ω, hc ω⟩

omit [IsProbabilityMeasure P] in
lemma law_path (hB : IsPreBrownianReal B P) (hc : ∀ ω, Continuous (B · ω)) :
    HasLaw (path B hc) wiener P := law_eq hB

omit [IsProbabilityMeasure P] in
/-- Step 1: `B^{(n)}` is a Brownian motion. -/
lemma law_scaled (hB : IsPreBrownianReal B P) (hc : ∀ ω, Continuous (B · ω)) {n : ℕ} (hn : 0 < n) :
    HasLaw (fun ω => scale n (path B hc ω)) wiener P := by
  have h : HasLaw (scale (n : ℝ≥0)) wiener wiener :=
    ⟨(measurable_scale _).aemeasurable, map_scale (by exact_mod_cast hn.ne')⟩
  exact h.comp (law_path hB hc)

omit [MeasurableSpace Ω] in
/-- Step 1: `W_n(k/n) = B^{(n)}(T_k/n)`. -/
lemma node (hc : ∀ ω, Continuous (B · ω)) {ω : Ω} (h0 : B 0 ω = 0) (hT : T 0 ω = 0) {n : ℕ}
    (hn : 0 < n) (k : ℕ) :
    (√n)⁻¹ * ∑ i ∈ Finset.range k, (B (T (i + 1) ω) ω - B (T i ω) ω)
      = scale n (path B hc ω) (T k ω / n) := by
  rw [Finset.sum_range_sub (fun i => B (T i ω) ω), hT, h0, sub_zero]
  change _ = (√((n : ℝ≥0) : ℝ))⁻¹ * B (n * (T k ω / n)) ω
  rw [mul_div_cancel₀ _ (by exact_mod_cast hn.ne'), NNReal.coe_natCast]

/-- Step 2, by the strong law of large numbers. -/
lemma times_close (hTm : ∀ k, Measurable (T k)) (hT0 : ∀ ω, T 0 ω = 0)
    (hi : iIndepFun (fun k ω => (T (k + 1) ω : ℝ) - T k ω) P)
    (hd : ∀ k, IdentDistrib (fun ω => (T (k + 1) ω : ℝ) - T k ω) (fun ω => (T 1 ω : ℝ) - T 0 ω) P P)
    (hint : Integrable (fun ω => (T 1 ω : ℝ) - T 0 ω) P)
    (hmean : ∫ ω, ((T 1 ω : ℝ) - T 0 ω) ∂P = 1) {h : ℝ} (hh : 0 < h) :
    Tendsto (fun n : ℕ => P {ω | h ≤ maxErr (fun k => T k ω) n + 1 / n}) atTop (𝓝 0) := by
  have h1 := strong_law_ae_real (fun k ω => (T (k + 1) ω : ℝ) - T k ω) hint
    (fun i j hij => hi.indepFun hij) hd
  have h2 : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => maxErr (fun k => T k ω) n + 1 / n) atTop (𝓝 0) := by
    filter_upwards [h1] with ω h
    simp only [zero_add] at h
    rw [hmean] at h
    have h' : Tendsto (fun k : ℕ => (T k ω : ℝ) / k) atTop (𝓝 1) := by
      refine h.congr fun k => ?_
      rw [Finset.sum_range_sub (fun i => (T i ω : ℝ)), hT0]; simp
    simpa using (maxErr_tendsto h').add tendsto_one_div_atTop_nhds_zero_nat
  have hm : ∀ n : ℕ, Measurable (fun ω => maxErr (fun k => (T k ω : ℝ)) n + 1 / n) := by
    intro n
    refine Measurable.add_const ?_ _
    have := Finset.measurable_sup' (s := Finset.range (n + 1)) ⟨0, by simp⟩
      (f := fun k ω => |(T k ω : ℝ) / n - k / n|) fun k _ => by
        have h4 : Measurable fun ω => (T k ω : ℝ) := measurable_coe_nnreal_real.comp (hTm k)
        exact ((h4.div_const _).sub_const _).norm
    convert this using 1
    ext ω
    exact (Finset.sup'_apply ⟨0, by simp⟩ (fun (k : ℕ) ω => |(T k ω : ℝ) / n - k / n|) ω).symm
  have h3 := tendstoInMeasure_iff_norm.1 (tendstoInMeasure_of_tendsto_ae
    (fun n => (hm n).aestronglyMeasurable) h2) h hh
  refine h3.congr fun n => ?_
  congr 1
  ext ω
  have : 0 ≤ maxErr (fun k => (T k ω : ℝ)) n + 1 / n :=
    add_nonneg ((abs_nonneg _).trans (le_maxErr _ (Nat.zero_le n))) (by positivity)
  simp only [mem_ofPred_eq, sub_zero, Real.norm_of_nonneg this]

/-- The walk embedded in the Brownian path. -/
def walk (B : ℝ≥0 → Ω → ℝ) (T : ℕ → Ω → ℝ≥0) (n : ℕ) (ω : Ω) : C(I, ℝ) :=
  rescaled n fun i => B (T (i + 1) ω) ω - B (T i ω) ω

omit [IsProbabilityMeasure P] in
/-- Step 3: `P(‖W_n - B^{(n)}‖ ≥ ε) → 0`. -/
lemma paths_close (hB : IsBrownianReal B P) (hc : ∀ ω, Continuous (B · ω)) (hT0 : ∀ ω, T 0 ω = 0)
    (h2 : ∀ h : ℝ, 0 < h →
      Tendsto (fun n : ℕ => P {ω | h ≤ maxErr (fun k => T k ω) n + 1 / n}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => P {ω | ε ≤ dist (walk B T n ω) (restr (scale n (path B hc ω)))})
      atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun η hη => ?_
  have hη2 : 0 < η / 2 := ENNReal.half_pos hη.ne'
  obtain ⟨h, h0, h1, hb⟩ := bad_small hε hη2
  filter_upwards [ENNReal.tendsto_nhds_zero.1 (h2 h h0) (η / 2) hη2, eventually_gt_atTop 0]
    with n hn hn0
  have hbad : P ((fun ω => scale n (path B hc ω)) ⁻¹' bad ε h) = wiener (bad ε h) :=
    (law_scaled hB.toIsPreBrownianReal hc hn0).measure_eq (p := (· ∈ bad ε h))
      (measurableSet_bad ε h)
  calc P {ω | ε ≤ dist (walk B T n ω) (restr (scale n (path B hc ω)))}
      ≤ P ({ω | h ≤ maxErr (fun k => T k ω) n + 1 / n} ∪
          (fun ω => scale n (path B hc ω)) ⁻¹' bad ε h) := by
        refine measure_mono_ae ?_
        filter_upwards [hB.eval_zero_ae_eq_zero] with ω hω hd
        by_contra hcon
        simp only [mem_union, not_or] at hcon
        refine absurd ?_ (not_lt.2 hd)
        exact close hn0 (τ := fun k => T k ω) hε (fun k hk => le_maxErr _ hk)
          (not_le.1 hcon.1).le h1 hcon.2 fun k _ => node hc hω (hT0 ω) hn0 k
    _ ≤ η / 2 + η / 2 := (measure_union_le _ _).trans (add_le_add hn (hbad.trans_le hb.le))
    _ = η := ENNReal.add_halves η

/-- Step 4: `E(F(W_n)) → E(F(B))` for the embedded walk. -/
lemma functional (hB : IsBrownianReal B P) (hc : ∀ ω, Continuous (B · ω))
    (hWm : ∀ n, AEMeasurable (walk B T n) P)
    (h3 : ∀ ε : ℝ, 0 < ε → Tendsto
      (fun n : ℕ => P {ω | ε ≤ dist (walk B T n ω) (restr (scale n (path B hc ω)))}) atTop (𝓝 0))
    {F : C(I, ℝ) → ℝ} (hF : Measurable F) {K : ℝ} (hK : ∀ w, |F w| ≤ K)
    (hcont : ∀ᵐ w ∂wiener, ContinuousAt F (restr w)) :
    Tendsto (fun n => ∫ ω, F (walk B T n ω) ∂P) atTop (𝓝 (∫ w, F (restr w) ∂wiener)) := by
  have hFr : Measurable fun w => F (restr w) := hF.comp measurable_restr
  -- dominated convergence for the oscillation
  have hosc : Tendsto (fun m : ℕ => ∫⁻ w, osc F (1 / (m + 1)) (restr w) ∂wiener) atTop (𝓝 0) := by
    have := tendsto_lintegral_of_dominated_convergence (μ := wiener)
      (F := fun (m : ℕ) w => osc F (1 / (m + 1)) (restr w)) (f := fun _ => 0)
      (fun _ => ENNReal.ofReal (2 * K)) (fun m => (measurable_osc F _).comp measurable_restr)
      (fun m => ae_of_all _ fun w => osc_le F hK _ _)
      (by rw [lintegral_const, measure_univ, mul_one]; exact ENNReal.ofReal_ne_top)
      (by filter_upwards [hcont] with w hw using osc_tendsto F hw)
    simpa using this
  have hsmall : Tendsto (fun n : ℕ => ∫⁻ ω, ENNReal.ofReal
      |F (walk B T n ω) - F (restr (scale n (path B hc ω)))| ∂P) atTop (𝓝 0) := by
    refine ENNReal.tendsto_nhds_zero.2 fun η hη => ?_
    have hη2 : 0 < η / 2 := ENNReal.half_pos hη.ne'
    obtain ⟨m, hm⟩ := (ENNReal.tendsto_nhds_zero.1 hosc (η / 2) hη2).exists
    set ε : ℝ := 1 / (m + 1) with hε
    have hε0 : 0 < ε := by positivity
    have h4 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (2 * K)) (h3 ε hε0)
      (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at h4
    filter_upwards [ENNReal.tendsto_nhds_zero.1 h4 (η / 2) hη2, eventually_gt_atTop 0]
      with n hn hn0
    have hL := law_scaled hB.toIsPreBrownianReal hc hn0
    set D := {ω | ε ≤ dist (walk B T n ω) (restr (scale n (path B hc ω)))} with hD
    have hDm : NullMeasurableSet D P := by
      have h5 : AEMeasurable (fun ω => restr (scale n (path B hc ω))) P :=
        measurable_restr.comp_aemeasurable hL.aemeasurable
      exact nullMeasurableSet_le aemeasurable_const ((hWm n).dist h5)
    have hOm : Measurable (fun w => osc F ε (restr w)) := (measurable_osc F ε).comp measurable_restr
    calc ∫⁻ ω, ENNReal.ofReal |F (walk B T n ω) - F (restr (scale n (path B hc ω)))| ∂P
        ≤ ∫⁻ ω, (osc F ε (restr (scale n (path B hc ω)))
            + D.indicator (fun _ => ENNReal.ofReal (2 * K)) ω) ∂P := by
          refine lintegral_mono fun ω => ?_
          by_cases hω : ω ∈ D
          · rw [indicator_of_mem hω]
            refine le_add_left (ENNReal.ofReal_le_ofReal ?_)
            linarith [abs_sub (F (walk B T n ω)) (F (restr (scale n (path B hc ω)))),
              hK (walk B T n ω), hK (restr (scale n (path B hc ω)))]
          · rw [indicator_of_notMem hω, add_zero]
            have h6 : dist (walk B T n ω) (restr (scale n (path B hc ω))) < ε := not_le.1 hω
            exact le_iSup₂_of_le _ h6 (le_iSup₂_of_le _ (by rwa [dist_self]) le_rfl)
      _ = ∫⁻ w, osc F ε (restr w) ∂wiener + ENNReal.ofReal (2 * K) * P D := by
          have hO : AEMeasurable (fun ω => osc F ε (restr (scale n (path B hc ω)))) P :=
            hOm.comp_aemeasurable hL.aemeasurable
          rw [lintegral_add_left' hO, lintegral_indicator_const₀ hDm,
            ← hL.lintegral_comp hOm.aemeasurable]
      _ ≤ η / 2 + η / 2 := add_le_add hm hn
      _ = η := ENNReal.add_halves η
  -- `B^{(n)}` is distributed as `B`
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hreal := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hsmall
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hreal
  filter_upwards [eventually_gt_atTop 0] with n hn0
  have hL := law_scaled hB.toIsPreBrownianReal hc hn0
  have i1 : Integrable (fun ω => F (walk B T n ω)) P :=
    Integrable.of_bound (hF.comp_aemeasurable (hWm n)).aestronglyMeasurable K
      (ae_of_all _ fun _ => hK _)
  have i2 : Integrable (fun ω => F (restr (scale n (path B hc ω)))) P :=
    Integrable.of_bound (hFr.comp_aemeasurable hL.aemeasurable).aestronglyMeasurable K
      (ae_of_all _ fun _ => hK _)
  have e : ∫ w, F (restr w) ∂wiener = ∫ ω, F (restr (scale n (path B hc ω))) ∂P :=
    (hL.integral_comp hFr.aestronglyMeasurable).symm
  rw [e, ← integral_sub i1 i2]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => norm_nonneg _)
    (i1.sub i2).norm.aestronglyMeasurable

end coupling

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
  [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {B : ℝ≥0 → Ω' → ℝ}

/-- The main statement of `prob.donsker.theorem`: `E(F(W_n)) → E(F(B))` for a bounded Borel
function `F` that is almost surely continuous at `B`. -/
theorem donsker (hX : ∀ i, AEMeasurable (X i) P) (hi : iIndepFun X P)
    (hd : ∀ i, IdentDistrib (X i) (X 0) P P) (h0 : ∫ ω, X 0 ω ∂P = 0)
    (h2 : ∫ ω, X 0 ω ^ 2 ∂P = 1) (hB : IsBrownianReal B P') (hc : ∀ ω, Continuous (B · ω))
    {F : C(I, ℝ) → ℝ} (hF : Measurable F) {K : ℝ} (hK : ∀ w, |F w| ≤ K)
    (hcont : ∀ᵐ ω ∂P', ContinuousAt F (restr (path B hc ω))) :
    Tendsto (fun n => ∫ ω, F (rescaled n fun i => X i ω) ∂P) atTop
      (𝓝 (∫ ω, F (restr (path B hc ω)) ∂P')) := by
  obtain ⟨Ω₁, _, P₁, _, β, T, b1, b2, b3, b4, b5, -, b7, b8, b9, b10, b11, b12⟩ :=
    Embedding.embedding (hX 0) h0 h2
  have hLB := law_path hB.toIsPreBrownianReal hc
  have hFr : Measurable fun w => F (restr w) := hF.comp measurable_restr
  -- the set of the continuity points of `F` is Borel
  have hcm : MeasurableSet {w : Traj | ContinuousAt F (restr w)} :=
    measurable_restr (measurableSet_of_continuousAt F)
  have hcont' : ∀ᵐ w ∂wiener, ContinuousAt F (restr w) := by
    rw [← hLB.map_eq]
    exact (ae_map_iff hLB.aemeasurable hcm).2 hcont
  -- Step 1: the steps `X_i` and the increments of `β` have the same joint distribution
  let Y : ℕ → Ω₁ → ℝ := fun k ω => β (T (k + 1) ω) ω - β (T k ω) ω
  have hY : ∀ i, AEMeasurable (Y i) P₁ := fun i => (b8 i).aemeasurable_fst
  have hj : P.map (fun ω i => X i ω) = P₁.map (fun ω i => Y i ω) := by
    rw [(iIndepFun_iff_map_fun_eq_infinitePi_map₀' hX).1 hi,
      (iIndepFun_iff_map_fun_eq_infinitePi_map₀' hY).1 b7]
    congr 1
    ext1 i
    rw [(hd i).map_eq, (b8 i).map_eq]
  have hFn : ∀ n, Measurable fun x => F (rescaled n x) := fun n => hF.comp (measurable_rescaled n)
  have e : ∀ n, ∫ ω, F (rescaled n fun i => X i ω) ∂P = ∫ ω, F (walk β T n ω) ∂P₁ := by
    intro n
    rw [← integral_map (φ := fun ω i => X i ω) (f := fun x => F (rescaled n x))
      (aemeasurable_pi_iff.2 hX) (hFn n).aestronglyMeasurable, hj,
      integral_map (aemeasurable_pi_iff.2 hY) (hFn n).aestronglyMeasurable]
    rfl
  simp_rw [e]
  rw [show ∫ ω, F (restr (path B hc ω)) ∂P' = ∫ w, F (restr w) ∂wiener from
    hLB.integral_comp hFr.aestronglyMeasurable]
  refine functional b1 b2 (fun n => (measurable_rescaled n).comp_aemeasurable
    (aemeasurable_pi_iff.2 hY)) (fun ε hε => paths_close b1 b2 b5 (fun h hh => ?_) hε) hF hK hcont'
  exact times_close b4 b5 b9 b10 (b11 0) (b12 0) hh

/-- Step 5: `Φ(W_n)` converges in distribution to `Φ(B)`. -/
theorem donsker_distribution [IsProbabilityMeasure P'] (hX : ∀ i, AEMeasurable (X i) P)
    (hi : iIndepFun X P)
    (hd : ∀ i, IdentDistrib (X i) (X 0) P P) (h0 : ∫ ω, X 0 ω ∂P = 0)
    (h2 : ∫ ω, X 0 ω ^ 2 ∂P = 1) (hB : IsBrownianReal B P') (hc : ∀ ω, Continuous (B · ω))
    {Φ : C(I, ℝ) → ℝ} (hΦ : Measurable Φ)
    (hcont : ∀ᵐ ω ∂P', ContinuousAt Φ (restr (path B hc ω))) :
    TendstoInDistribution (fun n ω => Φ (rescaled n fun i => X i ω)) atTop
      (fun ω => Φ (restr (path B hc ω))) (fun _ => P) P' := by
  refine (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ (fun n => ?_) ?_).2 fun g => ?_
  · exact (hΦ.comp (measurable_rescaled n)).comp_aemeasurable (aemeasurable_pi_iff.2 hX)
  · exact (hΦ.comp measurable_restr).comp_aemeasurable
      (law_path hB.toIsPreBrownianReal hc).aemeasurable
  · refine donsker hX hi hd h0 h2 hB hc (F := g ∘ Φ) (g.continuous.measurable.comp hΦ)
      (fun w => g.norm_coe_le_norm _) ?_
    filter_upwards [hcont] with ω hω using g.continuous.continuousAt.comp hω

/-- `prob.donsker.theorem.proof`: Donsker's theorem, with both of its statements. -/
theorem donsker_theorem [IsProbabilityMeasure P'] (hX : ∀ i, AEMeasurable (X i) P)
    (hi : iIndepFun X P) (hd : ∀ i, IdentDistrib (X i) (X 0) P P) (h0 : ∫ ω, X 0 ω ∂P = 0)
    (h2 : ∫ ω, X 0 ω ^ 2 ∂P = 1) (hB : IsBrownianReal B P') (hc : ∀ ω, Continuous (B · ω)) :
    (∀ F : C(I, ℝ) → ℝ, Measurable F → (∃ K, ∀ w, |F w| ≤ K) →
      (∀ᵐ ω ∂P', ContinuousAt F (restr (path B hc ω))) →
      Tendsto (fun n => ∫ ω, F (rescaled n fun i => X i ω) ∂P) atTop
        (𝓝 (∫ ω, F (restr (path B hc ω)) ∂P'))) ∧
    ∀ Φ : C(I, ℝ) → ℝ, Measurable Φ → (∀ᵐ ω ∂P', ContinuousAt Φ (restr (path B hc ω))) →
      TendstoInDistribution (fun n ω => Φ (rescaled n fun i => X i ω)) atTop
        (fun ω => Φ (restr (path B hc ω))) (fun _ => P) P' :=
  ⟨fun _ hF ⟨_, hK⟩ hcont => donsker hX hi hd h0 h2 hB hc hF hK hcont,
    fun _ hΦ hcont => donsker_distribution hX hi hd h0 h2 hB hc hΦ hcont⟩

end Arche.Lessons.ProbDonsker.Donsker
