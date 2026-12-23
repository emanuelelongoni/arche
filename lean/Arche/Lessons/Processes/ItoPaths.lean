import Arche.Lessons.Processes.ItoProcesses
import TauCeti.Probability.Martingale.MaximalInequality.L2

/-!
The martingales `M_t = ∫₀ᵗ H dB` of simple processes, for part (c) of `prob.processes.ito`: the
conditional means, continuous paths, and the bound for the largest value from
`prob.martingales.doob` on finite sets of times (Step 4).
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace Arche.Lessons.Processes.ItoPaths
open Brownian.Shared Brownian.StoppingTimes SimpleIntegral ItoExtension ItoProcesses

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

/-- `M_t = ∑ ξ_i (B_{min(t, t_{i+1})} - B_{min(t, t_i)})`. -/
noncomputable def path (H : Simple B P T) (t : ℝ≥0) (ω : Ω) : ℝ :=
  H.sum (fun u => B (min t u) ω) ω

theorem le_last (H : Simple B P T) (k) : H.t k ≤ T := by
  have := H.mono.monotone (Fin.le_last k); rwa [H.last] at this

theorem continuous_path (hc : ∀ ω, Continuous fun t => B t ω) (H : Simple B P T) (ω : Ω) :
    Continuous fun t => path H t ω := by
  have (u : ℝ≥0) : Continuous fun t => B (min t u) ω :=
    (hc ω).comp (continuous_id.min continuous_const)
  unfold path Simple.sum
  exact continuous_finsetSum _ fun i _ => continuous_const.mul ((this _).sub (this _))

theorem path_last (H : Simple B P T) {t : ℝ≥0} (ht : T ≤ t) (ω : Ω) : path H t ω = H.int ω := by
  simp only [path, Simple.sum, Simple.int, min_eq_right ((le_last H _).trans ht)]

/-- We may assume that `s` and `t` are points of the partition: `1_A H 1_{(s,t]}` is simple for
`A ∈ F_s`. -/
theorem window (H : Simple B P T) {s t : ℝ≥0} (hst : s ≤ t) (ht : t ≤ T) {A : Set Ω}
    (hA : MeasurableSet[known B P s] A) : ∃ K : Simple B P T, ∀ G ω,
      K.sum G ω = A.indicator 1 ω * H.sum (fun u => G (max s (min t u))) ω := by
  classical
  have mono : Monotone fun u => max s (min t u) := fun u v h => by dsimp; gcongr
  have hm (i : Fin H.m) : Measurable[known B P (max s (min t (H.t i.castSucc)))]
      (if H.t i.castSucc ≤ t then A.indicator (H.ξ i) else 0) := by
    split_ifs with hi
    · refine Measurable.indicator ((H.meas i).mono (known_mono ?_) le_rfl)
        (known_mono (le_max_left _ _) _ hA)
      exact (le_min hi le_rfl).trans (le_max_right _ _)
    · exact measurable_const
  have hb (i : Fin H.m) : ∃ C, ∀ ω,
      |(if H.t i.castSucc ≤ t then A.indicator (H.ξ i) else 0) ω| ≤ C := by
    obtain ⟨C, hC⟩ := H.bdd i
    refine ⟨C, fun ω => ?_⟩
    have := (abs_nonneg _).trans (hC ω)
    split_ifs
    · by_cases hω : ω ∈ A
      · rw [indicator_of_mem hω]; exact hC ω
      · rw [indicator_of_notMem hω, abs_zero]; exact this
    · simpa using this
  obtain ⟨K, hK⟩ := exists_simple (B := B) (P := P) (T := T)
    (fun i : Fin H.m => max s (min t (H.t i.castSucc))) (fun i => max s (min t (H.t i.succ)))
    (fun i => mono (H.mono i.castSucc_lt_succ).le)
    (fun i => max_le (hst.trans ht) ((min_le_left _ _).trans ht)) _ hm hb
  refine ⟨K, fun G ω => ?_⟩
  rw [hK, Simple.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with hi
  · by_cases hω : ω ∈ A <;> simp [hω]
  · have h1 := min_eq_left (not_le.1 hi).le
    have h2 := min_eq_left ((not_le.1 hi).le.trans (H.mono i.castSucc_lt_succ).le)
    simp [h1, h2]

/-- `H 1_{[0,t]}` is simple, and its integral is `M_t`. -/
theorem cut_simple (H : Simple B P T) {t : ℝ≥0} (ht : t ≤ T) : ∃ K : Simple B P T,
    (∀ ω, K.int ω = path H t ω) ∧ ∀ z, K.fn z = {z : ℝ × Ω | z.1 ≤ t}.indicator H.fn z := by
  obtain ⟨K, hK⟩ := window H (zero_le : 0 ≤ t) ht (A := univ) .univ
  have e (u : ℝ≥0) : max 0 (min t u) = min t u := max_eq_right zero_le
  simp only [e, indicator_univ, Pi.one_apply, one_mul] at hK
  refine ⟨K, fun ω => (int_eq K ω).trans (hK _ ω), fun z => ?_⟩
  rw [K.fn_eq, hK]
  by_cases hz : z.1 ≤ t
  · rw [indicator_of_mem (by exact hz), H.fn_eq]
    simp [hz]
  · rw [indicator_of_notMem (by exact hz)]
    simp [Simple.sum, hz]

section
variable (h : IsBrownian B P)
include h

theorem memLp_path (H : Simple B P T) {t : ℝ≥0} (ht : t ≤ T) : MemLp (path H t) 2 P := by
  obtain ⟨K, hK, -⟩ := cut_simple H ht
  rw [← funext hK]
  exact K.memLp_int h

omit h in
theorem measurable_path (H : Simple B P T) (s : ℝ≥0) : Measurable[known B P s] (path H s) := by
  unfold path Simple.sum
  refine Finset.measurable_fun_sum _ fun i _ => ?_
  by_cases hi : H.t i.castSucc ≤ s
  · exact ((H.meas i).mono (known_mono hi) le_rfl).mul
      ((measurable_known (min_le_left _ _)).sub (measurable_known (min_le_left _ _)))
  · have h1 := min_eq_left (not_le.1 hi).le
    have h2 := min_eq_left ((not_le.1 hi).le.trans (H.mono i.castSucc_lt_succ).le)
    simp only [h1, h2, sub_self, mul_zero]
    exact measurable_const

/-- `E(M_t | F_s) = M_s` for simple processes. -/
theorem martingale_simple (H : Simple B P T) {s t : ℝ≥0} (hst : s ≤ t) (ht : t ≤ T) :
    P[path H t | known B P s] =ᵐ[P] path H s := by
  have := h.isProbabilityMeasure
  have i1 := (memLp_path h H ht).integrable one_le_two
  have i2 := (memLp_path h H (hst.trans ht)).integrable one_le_two
  refine (ae_eq_condExp_of_forall_setIntegral_eq (known_le h s) i1 (fun _ _ _ => i2.integrableOn)
    (fun A hA _ => ?_) (measurable_path H s).aestronglyMeasurable).symm
  obtain ⟨K, hK⟩ := window H hst ht hA
  have mA := known_le h s A hA
  have e : ∀ ω, K.int ω = A.indicator (fun ω => path H t ω - path H s ω) ω := fun ω => by
    rw [int_eq, hK]
    have key : H.sum (fun u => B (max s (min t u)) ω) ω = path H t ω - path H s ω := by
      have (u : ℝ≥0) : B (max s (min t u)) ω = B (min t u) ω - B (min s u) ω + B s ω := by
        rcases le_total u s with hu | hu
        · rw [min_eq_right (hu.trans hst), min_eq_right hu, max_eq_left hu]; ring
        · rw [min_eq_left hu, max_eq_right (le_min hst hu)]; ring
      simp only [path, Simple.sum, this, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [key]
    by_cases hω : ω ∈ A <;> simp [hω]
  have := K.mean_int h
  rw [integral_congr_ae (ae_of_all _ e), integral_indicator mA,
    integral_sub i1.integrableOn i2.integrableOn] at this
  linarith

/-- The inequality of `prob.martingales.doob` for the times `iT / (n + 1)`. -/
theorem finite_times (K : Simple B P T) (n : ℕ) :
    ∫ ω, (partialSups (fun k ω => ‖path K (min T (node T n k)) ω‖) (n + 1) ω) ^ 2 ∂P ≤
      4 * ∫ ω, K.int ω ^ 2 ∂P := by
  have := h.isProbabilityMeasure
  have mono : Monotone fun k => min T (node T n k) := fun i j hij => by
    dsimp only [node]; gcongr
  let F : Filtration ℕ ‹MeasurableSpace Ω› :=
    ⟨fun k => known B P (min T (node T n k)), fun i j hij => known_mono (mono hij),
      fun k => known_le h _⟩
  have hX : Martingale (fun k => path K (min T (node T n k))) F P :=
    ⟨fun k => (measurable_path K _).stronglyMeasurable,
      @fun i j hij => martingale_simple h K (mono hij) (min_le_left _ _)⟩
  have hT : T ≤ min T (node T n (n + 1)) := by
    refine le_min le_rfl (le_of_eq ?_)
    simp only [node, Nat.cast_add, Nat.cast_one]
    rw [mul_div_assoc, mul_div_cancel₀ _ (by positivity)]
  refine (hX.integral_sq_partialSups_norm_le (n + 1)
    (memLp_path h K (min_le_left _ _))).trans_eq ?_
  simp only [path_last K hT, Real.norm_eq_abs, sq_abs]

/-- By continuity of the paths, the bound holds for all times: `sup_t |M_t|²` has a measurable
bound with the mean at most `4 E(M_T²)`. -/
theorem all_times (hc : ∀ ω, Continuous fun t => B t ω) (K : Simple B P T) :
    ∃ R : Ω → ℝ≥0∞, Measurable R ∧ (∀ ω t, ENNReal.ofReal (path K t ω ^ 2) ≤ R ω) ∧
      ∫⁻ ω, R ω ∂P ≤ 4 * ENNReal.ofReal (∫ ω, K.int ω ^ 2 ∂P) := by
  have := h.isProbabilityMeasure
  let S : ℕ → Ω → ℝ := fun n =>
    partialSups (fun k ω => ‖path K (min T (node T n k)) ω‖) (n + 1)
  have mp (t : ℝ≥0) (ht : t ≤ T) : Measurable (path K t) :=
    (measurable_path K t).mono (known_le h t) le_rfl
  have memS (n : ℕ) : MemLp (S n) 2 P :=
    MemLp.partialSups fun j _ => (memLp_path h K (min_le_left _ _)).norm
  have mS (n : ℕ) : Measurable (S n) := by
    simp only [S, partialSups_apply]
    exact Finset.measurable_sup' _ fun k _ => (mp _ (min_le_left _ _)).norm
  refine ⟨fun ω => liminf (fun n => ENNReal.ofReal (S n ω ^ 2)) atTop,
    .liminf fun n => ((mS n).pow_const 2).ennreal_ofReal, fun ω t => ?_, ?_⟩
  · wlog ht : t ≤ T generalizing t
    · have := this T le_rfl
      rwa [path_last K le_rfl, ← path_last K (not_le.1 ht).le] at this
    rcases eq_or_lt_of_le (zero_le : 0 ≤ T) with hT | hT
    · have : ∀ t ω, path K t ω = 0 := fun t ω => by
        unfold path Simple.sum
        refine Finset.sum_eq_zero fun i _ => ?_
        have h1 : K.t i.succ = 0 := nonpos_iff_eq_zero.1 ((le_last K _).trans hT.ge)
        have h2 : K.t i.castSucc = 0 := nonpos_iff_eq_zero.1 ((le_last K _).trans hT.ge)
        simp only [h1, h2, sub_self, mul_zero]
      simp [this]
    -- the largest node before `t`
    let k : ℕ → ℕ := fun n => ⌊t * (n + 1) / T⌋₊
    have hk (n : ℕ) : k n ≤ n + 1 := by
      refine Nat.floor_le_of_le ?_
      rw [div_le_iff₀ hT, mul_comm]; push_cast; gcongr
    have near : Tendsto (fun n => min T (node T n (k n))) atTop (𝓝 t) := by
      have e (n : ℕ) : min T (node T n (k n)) = node T n (k n) := min_eq_right (node_le (hk n))
      simp_rw [e]
      rw [← NNReal.tendsto_coe, tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ => dist_nonneg) (g := fun n : ℕ => (T : ℝ) * (1 / (n + 1)))
        (fun n => ?_) (by simpa using
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (T : ℝ))
      have hT' : (0 : ℝ) < T := hT
      have hn : (0 : ℝ) < n + 1 := by positivity
      have h1 : (k n : ℝ) ≤ t * (n + 1) / T := by
        exact NNReal.coe_le_coe.2 (Nat.floor_le (zero_le : 0 ≤ t * (n + 1) / T))
      have h2 : (t * (n + 1) / T : ℝ) < k n + 1 := by
        exact NNReal.coe_lt_coe.2 (Nat.lt_floor_add_one (t * (n + 1) / T))
      rw [le_div_iff₀ hT'] at h1
      rw [div_lt_iff₀ hT'] at h2
      have e : ((node T n (k n) : ℝ≥0) : ℝ) = k n * T / (n + 1) := by simp [node]
      rw [Real.dist_eq, e, abs_sub_comm, abs_of_nonneg]
      · rw [mul_one_div, sub_le_iff_le_add, ← add_div, le_div_iff₀ hn]; linarith
      · rw [sub_nonneg, div_le_iff₀ hn]; exact h1
    have lim : Tendsto (fun n => ENNReal.ofReal (path K (min T (node T n (k n))) ω ^ 2)) atTop
        (𝓝 (ENNReal.ofReal (path K t ω ^ 2))) :=
      ENNReal.tendsto_ofReal ((((continuous_path hc K ω).tendsto t).comp near).pow 2)
    rw [← lim.liminf_eq]
    refine liminf_le_liminf (.of_forall fun n => ENNReal.ofReal_le_ofReal ?_)
    rw [← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    have := le_partialSups_of_le (fun k ω => ‖path K (min T (node T n k)) ω‖) (hk n) ω
    exact this
  · refine (lintegral_liminf_le fun n => ((mS n).pow_const 2).ennreal_ofReal).trans ?_
    refine (liminf_le_liminf (.of_forall fun n => ?_)).trans_eq (liminf_const (f := atTop (α := ℕ)) _)
    rw [← ofReal_integral_eq_lintegral_ofReal (memS n).integrable_sq (ae_of_all _ fun _ => sq_nonneg _),
      show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (finite_times h K n)

end

end Arche.Lessons.Processes.ItoPaths
