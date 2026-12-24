import Mathlib
import Arche.Lessons.AnalyticPrimes.Mertens
import Arche.Lessons.AnalyticPrimes.Zeta
import Arche.Lessons.ArithmeticFunctions.HarmonicSum

/-! The product of Mertens: nt.elementary-primes.mertens.proof. -/

namespace Arche.Lessons.ElementaryPrimes.Mertens
open Finset Real Filter Topology MeasureTheory
open AnalyticPrimes.Mertens (primes S reciprocal)
open ArithmeticFunctions.HarmonicSum (H gamma)
noncomputable section

/-- The constant of the certificate of `nt.functions.harmonic-sum` is Mathlib's. -/
lemma gamma_eq : gamma = eulerMascheroniConstant := by
  have h : Tendsto (fun n : ℕ => (harmonic n : ℝ) - log n) atTop (𝓝 gamma) := by
    refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ =>
      dist_nonneg) ((eventually_ge_atTop 1).mono fun n hn => ?_)
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 2))
    have h := ArithmeticFunctions.HarmonicSum.estimate (x := (n:ℝ)) (by exact_mod_cast hn)
    rw [Real.dist_eq]
    convert h using 4
    rw [H, Nat.floor_natCast, ArithmeticFunctions.HarmonicSum.h, harmonic_eq_sum_Icc]
    push_cast
    simp
  exact tendsto_nhds_unique h tendsto_harmonic_sub_log

/-- `D(t)`: the sum over the primes up to `exp t` minus the harmonic sum up to `t`. -/
def D (t : ℝ) : ℝ := S (exp t) - H t

/-- `D(t)` tends to `B - γ`. -/
lemma D_tendsto {B : ℝ} (hB : ∀ x ≥ (2 : ℝ), |S x - log (log x) - B| ≤ 8 / log x) :
    Tendsto D atTop (𝓝 (B - gamma)) := by
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ =>
    dist_nonneg) ((eventually_ge_atTop (1:ℝ)).mono fun t ht => ?_)
    ((tendsto_id (α := ℝ)).const_div_atTop 10))
  have h1 := hB (exp t) (by linarith [add_one_le_exp t])
  rw [log_exp] at h1
  have h2 := ArithmeticFunctions.HarmonicSum.estimate ht
  rw [Real.dist_eq, D]
  have e : S (exp t) - H t - (B - gamma) = (S (exp t) - log t - B) - (H t - log t - gamma) := by
    ring
  rw [e]
  refine (abs_sub _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
  simp only [id]
  ring

lemma S_mono {x y : ℝ} (h : x ≤ y) : S x ≤ S y := by
  refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun _ _ _ => by positivity
  simp only [primes, mem_filter, mem_Icc] at hp ⊢
  exact ⟨⟨hp.1.1, hp.1.2.trans (Nat.floor_mono h)⟩, hp.2⟩

lemma H_mono {x y : ℝ} (h : x ≤ y) : H x ≤ H y :=
  sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.floor_mono h))
    fun _ _ _ => by positivity

lemma S_nonneg (x : ℝ) : 0 ≤ S x := sum_nonneg fun _ _ => by positivity
lemma H_nonneg (x : ℝ) : 0 ≤ H x := by
  unfold H ArithmeticFunctions.HarmonicSum.h
  positivity

lemma D_measurable : Measurable D := by
  refine Measurable.sub ?_ ?_
  · exact (measurable_from_nat (f := fun n : ℕ =>
      ∑ p ∈ (Icc 0 n).filter Nat.Prime, 1 / (p:ℝ))).comp (Nat.measurable_floor.comp measurable_exp)
  · exact (measurable_from_nat (f := ArithmeticFunctions.HarmonicSum.h)).comp Nat.measurable_floor

/-- `D` is bounded. -/
lemma D_bounded {l : ℝ} (h : Tendsto D atTop (𝓝 l)) : ∃ C : ℝ, ∀ t, |D t| ≤ C := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp h 1 one_pos)
  refine ⟨|l| + 1 + S (exp T) + H T, fun t => ?_⟩
  rcases le_total T t with ht | ht
  · have h1 := hT t ht
    rw [Real.dist_eq] at h1
    have : |D t| ≤ |D t - l| + |l| := by
      have := abs_add_le (D t - l) l
      rwa [sub_add_cancel] at this
    linarith [S_nonneg (exp T), H_nonneg T]
  · have h1 := S_mono (exp_le_exp.mpr ht)
    have h2 := H_mono ht
    have := S_nonneg (exp t)
    have := H_nonneg t
    have := abs_nonneg l
    unfold D
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-! ### Step 1 -/

lemma kernel_int {δ : ℝ} (hδ : 0 < δ) (c : ℝ) :
    IntegrableOn (fun t => δ * exp (-δ * t)) (Set.Ioi c) :=
  (integrableOn_exp_mul_Ioi (by linarith) c).const_mul δ

lemma kernel_eq {δ : ℝ} (hδ : 0 < δ) (c : ℝ) :
    ∫ t in Set.Ioi c, δ * exp (-δ * t) = exp (-δ * c) := by
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith)]
  field_simp

/-- The weight `δ exp(-δ t)` cut off below `a`. -/
def cut (δ a : ℝ) : ℝ → ℝ := (Set.Ici a).indicator fun t => δ * exp (-δ * t)

lemma cut_int {δ : ℝ} (hδ : 0 < δ) (a : ℝ) : IntegrableOn (cut δ a) (Set.Ioi 0) :=
  (kernel_int hδ 0).indicator measurableSet_Ici

lemma cut_eq {δ a : ℝ} (hδ : 0 < δ) (ha : 0 ≤ a) :
    ∫ t in Set.Ioi 0, cut δ a t = exp (-δ * a) := by
  unfold cut
  rw [setIntegral_indicator measurableSet_Ici]
  rcases ha.eq_or_lt with h | h
  · subst h
    rw [Set.inter_eq_left.mpr Set.Ioi_subset_Ici_self, kernel_eq hδ]
  · rw [Set.inter_eq_right.mpr fun t ht => h.trans_le ht, integral_Ici_eq_integral_Ioi,
      kernel_eq hδ]

lemma cut_nonneg {δ : ℝ} (hδ : 0 < δ) (a t : ℝ) : 0 ≤ cut δ a t :=
  Set.indicator_nonneg (fun _ _ => by positivity) _

/-- The weight `1/p` of a prime. -/
def w (n : ℕ) : ℝ := if n.Prime then 1 / (n:ℝ) else 0

lemma w_nonneg (n : ℕ) : 0 ≤ w n := by unfold w; split <;> positivity

/-- `p^(-1-δ)` for a prime. -/
lemma w_exp (δ : ℝ) (n : ℕ) :
    w n * exp (-δ * log n) = if n.Prime then 1 / (n:ℝ) ^ (1 + δ) else 0 := by
  unfold w
  split
  next h =>
    have : (0:ℝ) < n := by exact_mod_cast h.pos
    rw [rpow_add this, rpow_one, rpow_def_of_pos this, one_div_mul_eq_div, neg_mul, exp_neg,
      mul_comm (log (n:ℝ))]
    field_simp
  next => simp

lemma summable_w {δ : ℝ} (hδ : 0 < δ) : Summable fun n => w n * exp (-δ * log n) := by
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (w_nonneg n) (exp_pos _).le) (fun n => ?_)
    (summable_one_div_nat_rpow.mpr (show 1 < 1 + δ by linarith))
  rw [w_exp]
  split
  · exact le_rfl
  · positivity

lemma hasSum_harm {δ : ℝ} (hδ : 0 < δ) :
    HasSum (fun n : ℕ => 1 / (n:ℝ) * exp (-δ * n)) (-log (1 - exp (-δ))) := by
  have h1 : exp (-δ) < 1 := by simpa using hδ
  have h := hasSum_pow_div_log_of_abs_lt_one (x := exp (-δ)) (by rwa [abs_of_pos (exp_pos _)])
  have h' : HasSum (fun n : ℕ => 1 / ((n + 1 : ℕ):ℝ) * exp (-δ * (n + 1 : ℕ)))
      (-log (1 - exp (-δ))) := by
    refine h.congr_fun fun n => ?_
    rw [← exp_natCast_mul]
    push_cast
    rw [one_div_mul_eq_div]
    ring_nf
  simpa using (hasSum_nat_add_iff (f := fun n : ℕ => 1 / (n:ℝ) * exp (-δ * n)) 1).mp h'

/-- The exchange of sum and integral. -/
lemma exchange {δ : ℝ} (hδ : 0 < δ) :
    ∑' n : ℕ, w n * exp (-δ * log n) - -log (1 - exp (-δ)) =
      ∫ t in Set.Ioi 0, D t * (δ * exp (-δ * t)) := by
  let G (n : ℕ) (t : ℝ) : ℝ := w n * cut δ (log n) t - 1 / (n:ℝ) * cut δ n t
  have i1 (n : ℕ) : IntegrableOn (fun t => w n * cut δ (log n) t) (Set.Ioi 0) :=
    (cut_int hδ _).const_mul _
  have i2 (n : ℕ) : IntegrableOn (fun t => 1 / (n:ℝ) * cut δ n t) (Set.Ioi 0) :=
    (cut_int hδ _).const_mul _
  have v1 (n : ℕ) : ∫ t in Set.Ioi 0, w n * cut δ (log n) t = w n * exp (-δ * log n) := by
    rw [integral_const_mul, cut_eq hδ (log_natCast_nonneg n)]
  have v2 (n : ℕ) : ∫ t in Set.Ioi 0, 1 / (n:ℝ) * cut δ n t = 1 / (n:ℝ) * exp (-δ * n) := by
    rw [integral_const_mul, cut_eq hδ (Nat.cast_nonneg n)]
  have hG : ∀ n, IntegrableOn (G n) (Set.Ioi 0) := fun n => (i1 n).sub (i2 n)
  have hN : Summable fun n => ∫ t in Set.Ioi 0, ‖G n t‖ := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_)
      ((summable_w hδ).add (hasSum_harm hδ).summable)
    rw [← v1, ← v2, ← integral_add (i1 n) (i2 n)]
    refine integral_mono (hG n).norm ((i1 n).add (i2 n)) fun t => ?_
    have a := mul_nonneg (w_nonneg n) (cut_nonneg hδ (log n) t)
    have b := mul_nonneg (show 0 ≤ 1 / (n:ℝ) by positivity) (cut_nonneg hδ n t)
    exact abs_le.mpr ⟨by simp only [G]; linarith, by simp only [G]; linarith⟩
  have h := (hasSum_integral_of_summable_integral_norm hG hN).tsum_eq
  have e (n : ℕ) : ∫ t in Set.Ioi 0, G n t =
      w n * exp (-δ * log n) - 1 / (n:ℝ) * exp (-δ * n) := by
    rw [← v1, ← v2, ← integral_sub (i1 n) (i2 n)]
  rw [tsum_congr e, (summable_w hδ).tsum_sub (hasSum_harm hδ).summable,
    (hasSum_harm hδ).tsum_eq] at h
  rw [h]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht0 : 0 < t := ht
  set N := ⌊exp t⌋₊ with hNdef
  have s : HasSum (fun n => G n t) (∑ n ∈ Icc 0 N, G n t) := by
    refine hasSum_sum_of_ne_finset_zero fun n hn => ?_
    have hn' : exp t < n := by
      rw [mem_Icc, not_and, not_le] at hn
      exact (Nat.floor_lt (exp_pos t).le).mp (hn (Nat.zero_le n))
    have n0 : (0:ℝ) < n := (exp_pos t).trans hn'
    have a1 : t ∉ Set.Ici (log n) := fun h => by
      have := (log_le_iff_le_exp n0).mp h
      linarith
    have a2 : t ∉ Set.Ici (n:ℝ) := fun h => by
      have : (n:ℝ) ≤ t := h
      linarith [add_one_le_exp t]
    simp [G, cut, Set.indicator_of_notMem a1, Set.indicator_of_notMem a2]
  rw [s.tsum_eq]
  simp only [G]
  rw [sum_sub_distrib, D, sub_mul]
  congr 1
  · unfold S primes
    rw [sum_filter, sum_mul]
    refine sum_congr rfl fun n hn => ?_
    unfold w
    split
    next hp =>
      have n0 : (0:ℝ) < n := by exact_mod_cast hp.pos
      have : t ∈ Set.Ici (log n) :=
        (log_le_iff_le_exp n0).mpr ((Nat.le_floor_iff (exp_pos t).le).mp (mem_Icc.mp hn).2)
      rw [cut, Set.indicator_of_mem this]
    next => simp
  · unfold H ArithmeticFunctions.HarmonicSum.h
    rw [sum_mul]
    have sub : Icc 1 ⌊t⌋₊ ⊆ Icc 0 N :=
      Icc_subset_Icc (Nat.zero_le 1) (Nat.floor_mono (by linarith [add_one_le_exp t]))
    rw [← sum_subset sub fun n _ hn => ?_]
    · refine sum_congr rfl fun n hn => ?_
      have : t ∈ Set.Ici (n:ℝ) := (Nat.le_floor_iff ht0.le).mp (mem_Icc.mp hn).2
      rw [cut, Set.indicator_of_mem this]
    · rcases Nat.eq_zero_or_pos n with h | h
      · simp [h]
      have : t ∉ Set.Ici (n:ℝ) := fun k => hn (mem_Icc.mpr ⟨h, Nat.le_floor k⟩)
      rw [cut, Set.indicator_of_notMem this, mul_zero]

/-- The weighted means of a bounded function tend to its limit. -/
lemma mean_tendsto {l : ℝ} (h : Tendsto D atTop (𝓝 l)) :
    Tendsto (fun δ : ℝ => ∫ t in Set.Ioi 0, D t * (δ * exp (-δ * t))) (𝓝[>] 0) (𝓝 l) := by
  obtain ⟨C, hC⟩ := D_bounded h
  have C0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨T, hT⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp h (ε / 2) (half_pos hε))
  set U := max T 0
  have small : Tendsto (fun δ : ℝ => (C + |l|) * (δ * U)) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun δ : ℝ => (C + |l|) * (δ * U) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  filter_upwards [small.eventually (gt_mem_nhds (half_pos hε)), self_mem_nhdsWithin]
    with δ hs hδ
  have hδ : 0 < δ := hδ
  have k0 (t : ℝ) : 0 ≤ δ * exp (-δ * t) := by positivity
  have iD : IntegrableOn (fun t => D t * (δ * exp (-δ * t))) (Set.Ioi 0) :=
    Integrable.bdd_mul (kernel_int hδ 0) D_measurable.aestronglyMeasurable
      (Eventually.of_forall hC)
  have il : IntegrableOn (fun t => l * (δ * exp (-δ * t))) (Set.Ioi 0) :=
    (kernel_int hδ 0).const_mul l
  have e : (∫ t in Set.Ioi 0, D t * (δ * exp (-δ * t))) - l =
      ∫ t in Set.Ioi 0, (D t - l) * (δ * exp (-δ * t)) := by
    have : l = ∫ t in Set.Ioi 0, l * (δ * exp (-δ * t)) := by
      rw [integral_const_mul, kernel_eq hδ]; simp
    conv_lhs => rw [this]
    rw [← integral_sub iD il]
    simp only [sub_mul]
  have iu : IntegrableOn (fun t => (Set.Iic U).indicator (fun _ => (C + |l|) * δ) t)
      (Set.Ioi 0) := by
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Iic, IntegrableOn,
      Measure.restrict_restrict measurableSet_Iic, Set.inter_comm, Set.Ioi_inter_Iic]
    exact integrableOn_const (by simp)
  have b : ‖∫ t in Set.Ioi 0, (D t - l) * (δ * exp (-δ * t))‖ ≤
      ∫ t in Set.Ioi 0, (ε / 2 * (δ * exp (-δ * t)) +
        (Set.Iic U).indicator (fun _ => (C + |l|) * δ) t) := by
    refine norm_integral_le_of_norm_le (((kernel_int hδ 0).const_mul _).add iu) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
    have ht : 0 < t := ht
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (k0 t)]
    have a1 : |D t - l| ≤ C + |l| := (abs_sub _ _).trans (add_le_add_left (hC t) _)
    by_cases hU : t ∈ Set.Iic U
    · rw [Set.indicator_of_mem hU]
      have : δ * exp (-δ * t) ≤ δ :=
        mul_le_of_le_one_right hδ.le (exp_le_one_iff.mpr (by nlinarith))
      have := mul_le_mul a1 this (k0 t) (by positivity)
      have := mul_nonneg (half_pos hε).le (k0 t)
      linarith
    · rw [Set.indicator_of_notMem hU, add_zero]
      have : T ≤ t := (le_max_left _ _).trans (not_le.mp hU).le
      have := hT t this
      rw [Real.dist_eq] at this
      exact mul_le_mul_of_nonneg_right this.le (k0 t)
  have c : ∫ t in Set.Ioi 0, (ε / 2 * (δ * exp (-δ * t)) +
      (Set.Iic U).indicator (fun _ => (C + |l|) * δ) t) = ε / 2 + (C + |l|) * (δ * U) := by
    rw [integral_add ((kernel_int hδ 0).const_mul _) iu, integral_const_mul, kernel_eq hδ,
      setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic, setIntegral_const]
    have : (volume : Measure ℝ).real (Set.Ioc 0 U) = U := by
      rw [Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (le_max_right _ _)]
    rw [this]
    simp
    ring
  rw [Real.dist_eq, e, ← Real.norm_eq_abs]
  rw [c] at b
  linarith

/-- Step 1. -/
theorem step_one {B : ℝ} (hB : ∀ x ≥ (2 : ℝ), |S x - log (log x) - B| ≤ 8 / log x) :
    Tendsto (fun δ : ℝ => ∑' n : ℕ, w n * exp (-δ * log n) - log (1 / (1 - exp (-δ))))
      (𝓝[>] 0) (𝓝 (B - gamma)) := by
  refine (mean_tendsto (D_tendsto hB)).congr' (eventually_mem_nhdsWithin.mono fun δ hδ => ?_)
  simp only [← exchange hδ, one_div, log_inv]

/-! ### Step 2 -/

/-- `ζ(1+δ)` as a real series. -/
def Z (δ : ℝ) : ℝ := ∑' n : ℕ, 1 / (n:ℝ) ^ (1 + δ)

lemma summable_Z {δ : ℝ} (hδ : 0 < δ) : Summable fun n : ℕ => 1 / (n:ℝ) ^ (1 + δ) :=
  summable_one_div_nat_rpow.mpr (by linarith)

lemma integral_power {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    ∫ t in (1:ℝ)..1 + N, t ^ (-(1 + δ)) = (1 - (1 + (N:ℝ)) ^ (-δ)) / δ := by
  rw [integral_rpow (Or.inr ⟨by linarith, ?_⟩)]
  · rw [show -(1 + δ) + 1 = -δ by ring, one_rpow]
    field_simp
    ring
  · rw [Set.uIcc_of_le (by linarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)])]
    exact fun h => by linarith [h.1]

lemma power_antitone {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    AntitoneOn (fun t : ℝ => t ^ (-(1 + δ))) (Set.Icc 1 (1 + N)) := fun a ha b _ hab =>
  rpow_le_rpow_of_nonpos (by linarith [ha.1]) hab (by linarith)

/-- Comparison with the integral: `1/δ ≤ ζ(1+δ) ≤ 1 + 1/δ`. -/
lemma Z_bounds {δ : ℝ} (hδ : 0 < δ) : 1 / δ ≤ Z δ ∧ Z δ ≤ 1 + 1 / δ := by
  have g (t : ℝ) (ht : 0 ≤ t) : t ^ (-(1 + δ)) = 1 / t ^ (1 + δ) := by
    rw [rpow_neg ht, one_div]
  constructor
  · have t : Tendsto (fun N : ℕ => (1 - (1 + (N:ℝ)) ^ (-δ)) / δ) atTop (𝓝 (1 / δ)) := by
      have h := (tendsto_rpow_neg_atTop hδ).comp
        (tendsto_atTop_add_const_left atTop (1:ℝ) (tendsto_natCast_atTop_atTop (R := ℝ)))
      simpa using (h.const_sub 1).div_const δ
    refine le_of_tendsto' t fun N => ?_
    rw [← integral_power hδ]
    refine (power_antitone hδ N).integral_le_sum.trans ?_
    have h := (summable_Z hδ).sum_le_tsum ((range N).map (addLeftEmbedding 1))
      fun _ _ => by positivity
    rw [sum_map] at h
    refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) h
    rw [g _ (by positivity)]
    simp
  · refine Real.tsum_le_of_sum_range_le (fun _ => by positivity) fun N => ?_
    have h1 : ∑ n ∈ range N, 1 / (n:ℝ) ^ (1 + δ) ≤ ∑ n ∈ range (N + 2), 1 / (n:ℝ) ^ (1 + δ) :=
      sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ => by positivity
    have h2 := (power_antitone hδ N).sum_le_integral
    rw [integral_power hδ] at h2
    have h3 : (1 - (1 + (N:ℝ)) ^ (-δ)) / δ ≤ 1 / δ := by
      gcongr
      have : (0:ℝ) ≤ (1 + (N:ℝ)) ^ (-δ) := by positivity
      linarith
    rw [sum_range_succ', sum_range_succ'] at h1
    have h4 : ∑ i ∈ range N, 1 / ((i + 1 + 1 : ℕ):ℝ) ^ (1 + δ) =
        ∑ i ∈ range N, ((1:ℝ) + ((i + 1 : ℕ):ℝ)) ^ (-(1 + δ)) := by
      refine sum_congr rfl fun i _ => ?_
      rw [g _ (by positivity)]
      congr 2
      push_cast
      ring
    rw [h4] at h1
    have h5 : (1:ℝ) / ((0 + 1 : ℕ):ℝ) ^ (1 + δ) = 1 := by simp
    have h6 : (1:ℝ) / ((0 : ℕ):ℝ) ^ (1 + δ) = 0 := by
      rw [Nat.cast_zero, zero_rpow (by linarith), div_zero]
    rw [h5, h6] at h1
    linarith

/-- Step 2. -/
theorem step_two :
    Tendsto (fun δ : ℝ => log (Z δ) - log (1 / (1 - exp (-δ)))) (𝓝[>] 0) (𝓝 0) := by
  have t1 : Tendsto (fun δ : ℝ => δ * Z δ) (𝓝[>] 0) (𝓝 1) := by
    have u : Tendsto (fun δ : ℝ => 1 + δ) (𝓝[>] 0) (𝓝 1) := by
      have : Continuous fun δ : ℝ => 1 + δ := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u ?_ ?_
    · refine eventually_mem_nhdsWithin.mono fun δ hδ => ?_
      have hδ : 0 < δ := hδ
      have := mul_le_mul_of_nonneg_left (Z_bounds hδ).1 hδ.le
      rwa [mul_one_div_cancel hδ.ne'] at this
    · refine eventually_mem_nhdsWithin.mono fun δ hδ => ?_
      have hδ : 0 < δ := hδ
      have := mul_le_mul_of_nonneg_left (Z_bounds hδ).2 hδ.le
      rw [mul_add, mul_one_div_cancel hδ.ne', mul_one] at this
      linarith
  have t2 : Tendsto (fun δ : ℝ => (1 - exp (-δ)) / δ) (𝓝[>] 0) (𝓝 1) := by
    have h : HasDerivAt (fun δ : ℝ => 1 - exp (-δ)) 1 0 := by
      simpa using ((hasDerivAt_neg (0:ℝ)).exp).const_sub 1
    have := (hasDerivAt_iff_tendsto_slope.mp h).mono_left
      (nhdsWithin_mono (0:ℝ) (show Set.Ioi (0:ℝ) ⊆ {0}ᶜ from fun x hx => (ne_of_gt hx)))
    refine this.congr fun δ => ?_
    simp [slope_def_field]
  have t3 := (continuousAt_log (one_ne_zero)).tendsto.comp (by simpa using t1.mul t2)
  rw [log_one] at t3
  refine t3.congr' (eventually_mem_nhdsWithin.mono fun δ hδ => ?_)
  have hδ : 0 < δ := hδ
  have e0 : 0 < 1 - exp (-δ) := by
    have : exp (-δ) < 1 := by simpa using hδ
    linarith
  have z0 : 0 < Z δ := (by positivity : 0 < 1 / δ).trans_le (Z_bounds hδ).1
  simp only [Function.comp_apply]
  rw [one_div, log_inv, sub_neg_eq_add, ← log_mul z0.ne' e0.ne']
  congr 1
  field_simp

/-! ### Step 3 -/

/-- The higher terms of the logarithm series, `∑_{k ≥ 2} r^k / k`. -/
def higher (r : ℝ) : ℝ := -log (1 - r) - r

lemma higher_series {r : ℝ} (h : |r| < 1) :
    HasSum (fun k : ℕ => r ^ (k + 2) / (k + 2)) (higher r) := by
  have := (hasSum_nat_add_iff' 1).mpr (hasSum_pow_div_log_of_abs_lt_one h)
  simp only [range_one, sum_singleton, Nat.cast_zero, zero_add, pow_one, div_one] at this
  refine this.congr_fun fun k => ?_
  push_cast
  ring_nf

lemma higher_bound {r : ℝ} (h : r ≤ 1 / 2) : 0 ≤ higher r ∧ higher r ≤ 2 * r ^ 2 := by
  have h1 : 0 < 1 - r := by linarith
  constructor
  · have := log_le_sub_one_of_pos h1
    unfold higher
    linarith
  · have := one_sub_inv_le_log_of_pos h1
    have e : (1 - r)⁻¹ - 1 - r = r ^ 2 / (1 - r) := by field_simp; ring
    have : r ^ 2 / (1 - r) ≤ 2 * r ^ 2 := by
      rw [div_le_iff₀ h1]
      nlinarith [sq_nonneg r]
    unfold higher
    linarith

/-- The higher terms for the prime `n` at `1 + δ`. -/
def corr (δ : ℝ) (n : ℕ) : ℝ := if n.Prime then higher (1 / (n:ℝ) ^ (1 + δ)) else 0

lemma prime_power {δ : ℝ} (hδ : 0 ≤ δ) {p : ℕ} (hp : p.Prime) :
    0 < 1 / (p:ℝ) ^ (1 + δ) ∧ 1 / (p:ℝ) ^ (1 + δ) ≤ 1 / p ∧ (1:ℝ) / p ≤ 1 / 2 := by
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h0 : (0:ℝ) < p := by linarith
  refine ⟨by positivity, one_div_le_one_div_of_le h0 ?_, one_div_le_one_div_of_le two_pos h2⟩
  conv_lhs => rw [← rpow_one (p:ℝ)]
  exact rpow_le_rpow_of_exponent_le (by linarith) (by linarith)

lemma corr_bound {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) : ‖corr δ n‖ ≤ 2 * (1 / (n:ℝ) ^ 2) := by
  unfold corr
  split
  next hp =>
    obtain ⟨a, b, c⟩ := prime_power hδ hp
    have h := higher_bound (b.trans c)
    rw [Real.norm_of_nonneg h.1]
    refine h.2.trans ?_
    rw [← one_div_pow]
    gcongr
  next => rw [norm_zero]; positivity

lemma summable_sq : Summable fun n : ℕ => 2 * (1 / (n:ℝ) ^ 2) :=
  (summable_one_div_nat_pow.mpr one_lt_two).mul_left 2

lemma summable_corr {δ : ℝ} (hδ : 0 ≤ δ) : Summable (corr δ) :=
  summable_sq.of_norm_bounded fun n => corr_bound hδ n

/-- `Q`, the double sum at `δ = 0`. -/
def Q : ℝ := ∑' n : ℕ, corr 0 n

lemma corr_tendsto : Tendsto (fun δ : ℝ => ∑' n, corr δ n) (𝓝[>] 0) (𝓝 Q) := by
  refine tendsto_tsum_of_dominated_convergence summable_sq (fun n => ?_)
    (eventually_mem_nhdsWithin.mono fun δ hδ n => corr_bound (le_of_lt hδ) n)
  unfold corr
  split
  next hp =>
    have p0 : (0:ℝ) < n := by exact_mod_cast hp.pos
    obtain ⟨a, b, c⟩ := prime_power le_rfl hp
    have h1 : ContinuousAt (fun δ : ℝ => 1 / (n:ℝ) ^ (1 + δ)) 0 := by
      refine ContinuousAt.div continuousAt_const ?_ (rpow_pos_of_pos p0 _).ne'
      exact ContinuousAt.rpow continuousAt_const (by fun_prop) (Or.inl p0.ne')
    have h2 : ContinuousAt higher (1 / (n:ℝ) ^ (1 + (0:ℝ))) := by
      unfold higher
      refine ContinuousAt.sub (ContinuousAt.neg (ContinuousAt.log (by fun_prop) ?_)) continuousAt_id
      linarith
    exact (ContinuousAt.comp (f := fun δ : ℝ => 1 / (n:ℝ) ^ (1 + δ)) h2 h1).tendsto.mono_left
      nhdsWithin_le_nhds
  next => exact tendsto_const_nhds

/-- Euler's product for real arguments, from the certificate of `nt.analytic.zeta`. -/
lemma euler {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun N : ℕ => ∏ p ∈ N.primesBelow, (1 - 1 / (p:ℝ) ^ (1 + δ))⁻¹) atTop (𝓝 (Z δ)) := by
  have hs : 1 < ((1 + δ : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; linarith
  obtain ⟨-, h1, -, h2, -⟩ := AnalyticPrimes.Zeta.certificate hs
  have e (n : ℕ) : (n:ℂ) ^ (-((1 + δ : ℝ) : ℂ)) = ((1 / (n:ℝ) ^ (1 + δ) : ℝ) : ℂ) := by
    rw [one_div, ← rpow_neg (Nat.cast_nonneg n), Complex.ofReal_cpow (Nat.cast_nonneg n)]
    push_cast
    rfl
  rw [← h1, tsum_congr e, ← Complex.ofReal_tsum] at h2
  rw [← tendsto_ofReal_iff]
  refine h2.congr fun N => ?_
  unfold AnalyticPrimes.Zeta.P
  rw [Complex.ofReal_prod]
  refine prod_congr rfl fun p _ => ?_
  rw [e]
  push_cast
  rfl

/-- The logarithm of Euler's product. -/
lemma log_Z {δ : ℝ} (hδ : 0 < δ) :
    log (Z δ) = ∑' n : ℕ, w n * exp (-δ * log n) + ∑' n, corr δ n := by
  have z0 : 0 < Z δ := (by positivity : 0 < 1 / δ).trans_le (Z_bounds hδ).1
  have t1 := (continuousAt_log z0.ne').tendsto.comp (euler hδ)
  have t2 := ((summable_w hδ).add (summable_corr hδ.le)).hasSum.tendsto_sum_nat
  rw [(summable_w hδ).tsum_add (summable_corr hδ.le)] at t2
  refine tendsto_nhds_unique (t1.congr fun N => ?_) t2
  simp only [Function.comp_apply]
  have pos (p : ℕ) (hp : p.Prime) : 0 < 1 - 1 / (p:ℝ) ^ (1 + δ) := by
    obtain ⟨a, b, c⟩ := prime_power hδ.le hp
    linarith
  rw [log_prod fun p hp => (inv_pos.mpr (pos p (Nat.prime_of_mem_primesBelow hp))).ne',
    Nat.primesBelow, sum_filter]
  refine sum_congr rfl fun n _ => ?_
  rw [w_exp]
  unfold corr higher
  split
  · rw [log_inv]; ring
  · simp

/-- Step 3: `B + Q = γ`. -/
theorem step_three {B : ℝ} (hB : ∀ x ≥ (2 : ℝ), |S x - log (log x) - B| ≤ 8 / log x) :
    B + Q = gamma := by
  have t := step_two.sub (step_one hB)
  have : Tendsto (fun δ : ℝ => ∑' n, corr δ n) (𝓝[>] 0) (𝓝 (0 - (B - gamma))) := by
    refine t.congr' (eventually_mem_nhdsWithin.mono fun δ hδ => ?_)
    rw [log_Z hδ]
    ring
  have := tendsto_nhds_unique corr_tendsto this
  linarith

/-! ### Step 4 -/

lemma corr_zero (n : ℕ) : corr 0 n = if n.Prime then higher (1 / (n:ℝ)) else 0 := by
  simp [corr]

lemma log_product {x : ℝ} (hx : 2 ≤ x) :
    log (log x * ∏ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 - 1 / (p:ℝ))) =
      -(S x - log (log x)) - ∑ n ∈ range (⌊x⌋₊ + 1), corr 0 n := by
  have l := log_pos (show 1 < x by linarith)
  have e : (Icc 1 ⌊x⌋₊).filter Nat.Prime = primes x := by
    ext p
    simp only [primes, mem_filter, mem_Icc]
    exact ⟨fun h => ⟨⟨Nat.zero_le _, h.1.2⟩, h.2⟩, fun h => ⟨⟨h.2.pos, h.1.2⟩, h.2⟩⟩
  have pos (p) (hp : p ∈ primes x) : 0 < 1 - 1 / (p:ℝ) := by
    obtain ⟨-, -, c⟩ := prime_power le_rfl (mem_filter.mp hp).2
    linarith
  have r : range (⌊x⌋₊ + 1) = Icc 0 ⌊x⌋₊ := by ext; simp
  rw [e, log_mul l.ne' (prod_pos pos).ne', log_prod fun p hp => (pos p hp).ne', r,
    sum_congr rfl fun n _ => corr_zero n, ← sum_filter]
  unfold S higher
  change _ = _ - ∑ n ∈ primes x, _
  rw [sum_sub_distrib, sum_neg_distrib]
  ring

/-! ### The numerical value -/

/-- `10⁹/1 + ⋯ + 10⁹/n`, rounded down in each term. -/
def low : ℕ → ℕ
  | 0 => 0
  | n + 1 => low n + 10 ^ 9 / (n + 1)

lemma low_le (n : ℕ) : (low n : ℝ) ≤ 10 ^ 9 * harmonic n ∧
    10 ^ 9 * (harmonic n : ℝ) ≤ low n + n := by
  induction n with
  | zero => simp [low]
  | succ n ih =>
    have a := Nat.floor_le (show (0:ℝ) ≤ 10 ^ 9 / ((n + 1 : ℕ):ℝ) by positivity)
    have b := Nat.lt_floor_add_one ((10:ℝ) ^ 9 / ((n + 1 : ℕ):ℝ))
    have e : ⌊(10:ℝ) ^ 9 / ((n + 1 : ℕ):ℝ)⌋₊ = 10 ^ 9 / (n + 1) := by
      rw [show (10:ℝ) ^ 9 = ((10 ^ 9 : ℕ):ℝ) by norm_num, Nat.floor_div_eq_div]
    rw [e] at a b
    rw [harmonic_succ, low]
    push_cast at a b ⊢
    rw [div_eq_mul_inv] at a b
    constructor <;> linarith [ih.1, ih.2]

/-- `0.5769 < γ < 0.5775`, from the harmonic numbers at `2047` and `2048`. -/
lemma gamma_bounds : 0.5769 < eulerMascheroniConstant ∧ eulerMascheroniConstant < 0.5775 := by
  have l1 := log_two_gt_d9
  have l2 := log_two_lt_d9
  have e : log (2048:ℝ) = 11 * log 2 := by
    rw [show (2048:ℝ) = 2 ^ 11 by norm_num, log_pow]; norm_num
  have a := eulerMascheroniSeq_lt_eulerMascheroniConstant 2047
  have b := eulerMascheroniConstant_lt_eulerMascheroniSeq' 2048
  unfold eulerMascheroniSeq at a
  unfold eulerMascheroniSeq' at b
  rw [show ((2047 : ℕ):ℝ) + 1 = 2048 by norm_num] at a
  rw [ite_eq_right (by norm_num), show ((2048 : ℕ):ℝ) = 2048 by norm_num] at b
  have k1 : 8201588000 ≤ low 2047 := by decide +kernel
  have k2 : low 2048 ≤ 8202080000 := by decide +kernel
  have k1' : (8201588000:ℝ) ≤ low 2047 := by exact_mod_cast k1
  have k2' : (low 2048:ℝ) ≤ 8202080000 := by exact_mod_cast k2
  have c := (low_le 2047).1
  have d := (low_le 2048).2
  rw [e] at a b
  rw [show ((2048 : ℕ):ℝ) = 2048 by norm_num] at d
  constructor <;> linarith

/-- `exp(-γ) = 0.561…`. -/
lemma value : 0.561 < exp (-eulerMascheroniConstant) ∧
    exp (-eulerMascheroniConstant) < 0.562 := by
  obtain ⟨a, b⟩ := gamma_bounds
  have u : exp 0.5775 ≤ 1.7820 := by
    refine (exp_bound' (by norm_num) (by norm_num) (show 0 < 8 by norm_num)).trans ?_
    norm_num [sum_range_succ, Nat.factorial]
  have l : 1.7800 ≤ exp 0.5769 := by
    refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 8)
    norm_num [sum_range_succ, Nat.factorial]
  have a' := exp_lt_exp.mpr a
  have b' := exp_lt_exp.mpr b
  have g := exp_pos eulerMascheroniConstant
  rw [exp_neg]
  constructor
  · rw [lt_inv_comm₀ (by norm_num) g]
    exact (b'.trans_le u).trans_le (by norm_num)
  · rw [inv_lt_comm₀ g (by norm_num)]
    exact lt_of_lt_of_le (by norm_num) (l.trans a'.le)

/-- nt.elementary-primes.mertens.proof. The third theorem of Mertens, with Mathlib's constant,
and the first three decimals of the limit. -/
theorem mertens :
    Tendsto (fun x : ℝ => log x * ∏ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 - 1 / (p:ℝ))) atTop
      (𝓝 (exp (-eulerMascheroniConstant))) ∧
    0.561 < exp (-eulerMascheroniConstant) ∧ exp (-eulerMascheroniConstant) < 0.562 := by
  refine ⟨?_, value⟩
  obtain ⟨B, hB⟩ := reciprocal
  have t1 : Tendsto (fun x => S x - log (log x)) atTop (𝓝 B) := by
    refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ =>
      dist_nonneg) ((eventually_ge_atTop (2:ℝ)).mono fun x hx => ?_)
      (tendsto_log_atTop.const_div_atTop 8))
    rw [Real.dist_eq]
    exact hB x hx
  have t2 : Tendsto (fun x : ℝ => ∑ n ∈ range (⌊x⌋₊ + 1), corr 0 n) atTop (𝓝 Q) :=
    (summable_corr le_rfl).hasSum.tendsto_sum_nat.comp
      ((tendsto_add_atTop_nat 1).comp (tendsto_nat_floor_atTop (α := ℝ)))
  have t := (t1.neg.sub t2).rexp
  rw [show -B - Q = -eulerMascheroniConstant by rw [← gamma_eq, ← step_three hB]; ring] at t
  refine t.congr' ((eventually_ge_atTop (2:ℝ)).mono fun x hx => ?_)
  rw [← log_product hx, exp_log]
  refine mul_pos (log_pos (by linarith)) (prod_pos fun p hp => ?_)
  obtain ⟨-, -, c⟩ := prime_power le_rfl (mem_filter.mp hp).2
  linarith

end
end Arche.Lessons.ElementaryPrimes.Mertens
