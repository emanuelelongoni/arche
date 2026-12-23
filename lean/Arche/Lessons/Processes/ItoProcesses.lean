import Arche.Lessons.Processes.ItoExtension
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
Part (b) of `prob.processes.ito`: a bounded process with continuous paths whose values at the time
`t` are measurable for `F_t` is a limit of simple processes (Step 3).
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace Arche.Lessons.Processes.ItoProcesses
open Brownian.Shared Brownian.StoppingTimes SimpleIntegral ItoExtension

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
  {H : ℝ≥0 → Ω → ℝ}

/-- A bounded process `H_t`, `0 ≤ t ≤ T`, with continuous paths for which `H_t` is measurable for
`F_t`. -/
structure IsAdapted (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (T : ℝ≥0) (H : ℝ≥0 → Ω → ℝ) : Prop where
  bdd : ∃ C, ∀ t ≤ T, ∀ ω, |H t ω| ≤ C
  continuous : ∀ ω, ContinuousOn (fun t => H t ω) (Iic T)
  meas : ∀ t ≤ T, Measurable[known B P t] (H t)

/-- The point `iT / (n + 1)`. -/
noncomputable def node (T : ℝ≥0) (n i : ℕ) : ℝ≥0 := i * T / (n + 1)

theorem node_le {n i : ℕ} (hi : i ≤ n + 1) : node T n i ≤ T := by
  rw [node, div_le_iff₀ (by positivity), mul_comm T]
  gcongr
  exact_mod_cast hi

theorem node_lt (hT : 0 < T) {n i j : ℕ} (h : i < j) : node T n i < node T n j := by
  unfold node; gcongr

theorem node_succ (T : ℝ≥0) (n i : ℕ) : node T n (i + 1) = node T n i + T / (n + 1) := by
  simp only [node, Nat.cast_add, Nat.cast_one]; ring

/-- The simple process `Hⁿ` with the values `H_{iT/(n+1)}`. -/
noncomputable def approx (hT : 0 < T) (h : IsAdapted B P T H) (n : ℕ) : Simple B P T where
  m := n + 1
  t i := node T n i
  zero := by simp [node]
  last := by
    simp only [node, Fin.val_last, Nat.cast_add, Nat.cast_one]
    rw [mul_div_assoc, mul_div_cancel₀ _ (by positivity)]
  mono i j hij := node_lt hT hij
  ξ i := H (node T n i)
  meas i := h.meas _ (node_le i.2.le)
  bdd i := h.bdd.imp fun C hC ω => hC _ (node_le i.2.le) ω

theorem approx_int (hT : 0 < T) (h : IsAdapted B P T H) (n : ℕ) (ω : Ω) : (approx hT h n).int ω =
    ∑ i ∈ Finset.range (n + 1), H (node T n i) ω * (B (node T n (i + 1)) ω - B (node T n i) ω) := by
  rw [Finset.sum_range]; rfl

/-- `Hⁿ_s = H_u` with a time `u < s` close to `s`. -/
theorem approx_fn (hT : 0 < T) (h : IsAdapted B P T H) (n : ℕ) {z : ℝ × Ω} (hz : z.1 ∈ Ioc (0 : ℝ) T) :
    ∃ u ≤ T, |(u : ℝ) - z.1| ≤ T / (n + 1) ∧ (approx hT h n).fn z = H u z.2 := by
  have hT' : (0 : ℝ) < T := hT
  have hn : (0 : ℝ) < n + 1 := by positivity
  set x := z.1 * (n + 1) / T with hx
  have x0 : 0 < x := by have := hz.1; positivity
  obtain ⟨k, hk⟩ : ∃ k, ⌈x⌉₊ = k + 1 := Nat.exists_eq_succ_of_ne_zero (Nat.ceil_pos.2 x0).ne'
  have h1 : (k : ℝ) < x := Nat.lt_ceil.1 (by omega)
  have h2 : x ≤ (k + 1 : ℕ) := hk ▸ Nat.le_ceil x
  have hkn : k < n + 1 := by
    have : x ≤ (n + 1 : ℕ) := by
      rw [hx, div_le_iff₀ hT', mul_comm]; push_cast
      exact mul_le_mul_of_nonneg_left hz.2 hn.le
    have := Nat.ceil_le.2 this
    omega
  have c (j : ℕ) : ((node T n j : ℝ≥0) : ℝ) = j * T / (n + 1) := by simp [node]
  have l1 : ((node T n k : ℝ≥0) : ℝ) < z.1 := by
    rw [c, div_lt_iff₀ hn]; rwa [hx, lt_div_iff₀ hT'] at h1
  have l2 : z.1 ≤ (node T n (k + 1) : ℝ≥0) := by
    rw [c, le_div_iff₀ hn]; rwa [hx, div_le_iff₀ hT'] at h2
  refine ⟨node T n k, node_le hkn.le, ?_, ?_⟩
  · rw [node_succ] at l2
    push_cast at l2
    rw [abs_of_neg (by linarith)]; linarith
  · refine (Finset.sum_eq_single (⟨k, hkn⟩ : Fin (n + 1)) (fun j _ hj => ?_)
      fun hk => (hk (Finset.mem_univ _)).elim).trans ?_
    · refine indicator_of_notMem (fun hj' => ?_) _
      have hj : (j : ℕ) ≠ k := fun e => hj (Fin.ext e)
      rcases lt_or_gt_of_ne hj with hj | hj
      · have : node T n (j + 1) ≤ node T n k := by
          rcases eq_or_lt_of_le (Nat.succ_le_iff.2 hj) with e | e
          · exact (congrArg _ e).le
          · exact (node_lt hT e).le
        exact absurd (hj'.2.trans (NNReal.coe_le_coe.2 this)) (not_le.2 l1)
      · have : node T n (k + 1) ≤ node T n j := by
          rcases eq_or_lt_of_le (Nat.succ_le_iff.2 hj) with e | e
          · exact (congrArg _ e).le
          · exact (node_lt hT e).le
        exact absurd (l2.trans (NNReal.coe_le_coe.2 this)) (not_le.2 hj'.1)
    · exact indicator_of_mem (s := Ioc ((node T n k : ℝ≥0) : ℝ) (node T n (k + 1) : ℝ≥0)) ⟨l1, l2⟩ _

/-- `H` as a function on `[0, T] × Ω`. -/
def onSpace (H : ℝ≥0 → Ω → ℝ) (z : ℝ × Ω) : ℝ := H z.1.toNNReal z.2

theorem ae_mem [SFinite P] : ∀ᵐ z ∂space T P, z.1 ∈ Ioc (0 : ℝ) T :=
  Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)

/-- `Hⁿ_t → H_t` for all `t ∈ (0, T]`, since the paths are continuous. -/
theorem approx_tendsto (hT : 0 < T) (h : IsAdapted B P T H) {z : ℝ × Ω} (hz : z.1 ∈ Ioc (0 : ℝ) T) :
    Tendsto (fun n => (approx hT h n).fn z) atTop (𝓝 (onSpace H z)) := by
  choose u hu h1 h2 using fun n => approx_fn hT h n hz
  simp_rw [h2]
  have hz' : z.1.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.2 hz.2
  refine (h.continuous z.2 _ hz').tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall hu⟩)
  rw [← NNReal.tendsto_coe, Real.coe_toNNReal _ hz.1.le, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => (Real.dist_eq _ _).trans_le (h1 n)) ?_
  have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (T : ℝ)
  simpa [div_eq_mul_inv] using this

theorem memLp_process (hB : IsBrownian B P) (hT : 0 < T) (h : IsAdapted B P T H) :
    MemLp (onSpace H) 2 (space T P) := by
  have := hB.isProbabilityMeasure
  obtain ⟨C, hC⟩ := h.bdd
  refine MemLp.of_bound (aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => ((approx hT h n).measurable_fn hB).aestronglyMeasurable) ?_) C ?_
  · filter_upwards [ae_mem] with z hz using approx_tendsto hT h hz
  · filter_upwards [ae_mem] with z hz using hC _ (Real.toNNReal_le_iff_le_coe.2 hz.2) _

/-- As `H` is bounded, the convergence also holds in `L²`. -/
theorem approx_tendsto_Lp (hB : IsBrownian B P) (hT : 0 < T) (h : IsAdapted B P T H) :
    Tendsto (fun n => (((approx hT h n).memLp_fn hB).toLp : Lp ℝ 2 (space T P))) atTop
      (𝓝 (memLp_process hB hT h).toLp) := by
  have := hB.isProbabilityMeasure
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'']
  have m1 (n : ℕ) := ((approx hT h n).measurable_fn hB).aemeasurable (μ := space T P)
  have m2 := (memLp_process hB hT h).aestronglyMeasurable.aemeasurable
  obtain ⟨C, hC⟩ := h.bdd
  refine Brownian.Gaussian.tendsto_eLpNorm (fun n => (m1 n).sub m2) ?_
  have := tendsto_lintegral_of_dominated_convergence' (μ := space T P)
    (F := fun n z => ENNReal.ofReal (((approx hT h n).fn - onSpace H) z ^ 2)) (f := fun _ => 0)
    (fun _ => ENNReal.ofReal ((2 * C) ^ 2))
    (fun n => (((m1 n).sub m2).pow_const 2).ennreal_ofReal) (fun n => ?_) ?_ ?_
  · simpa using this
  · filter_upwards [ae_mem] with z hz
    refine ENNReal.ofReal_le_ofReal (sq_le_sq' ?_ ?_)
    all_goals
      obtain ⟨u, hu, -, e⟩ := approx_fn hT h n hz
      have a := abs_le.1 (hC u hu z.2)
      have b := abs_le.1 (hC _ (Real.toNNReal_le_iff_le_coe.2 hz.2) z.2)
      rw [Pi.sub_apply, e, onSpace]
      linarith [a.1, a.2, b.1, b.2]
  · simp [ENNReal.mul_eq_top]
  · filter_upwards [ae_mem] with z hz
    have := ((approx_tendsto hT h hz).sub_const (onSpace H z)).pow 2
    rw [sub_self, zero_pow two_ne_zero] at this
    simpa using ENNReal.tendsto_ofReal this

/-- Part (b): `H` is in `𝓗`. -/
theorem process_mem (hB : IsBrownian B P) (hT : 0 < T) (h : IsAdapted B P T H) :
    (memLp_process hB hT h).toLp ∈ closed B P T :=
  (simples B P T).isClosed_topologicalClosure.mem_of_tendsto (approx_tendsto_Lp hB hT h)
    (.of_forall fun n => (cls hB (approx hT h n)).2)

/-- The integrals of the simple processes `Hⁿ` tend to the integral of `H` in `L²`. -/
theorem approx_int_tendsto (hB : IsBrownian B P) (hT : 0 < T) (h : IsAdapted B P T H) :
    Tendsto (fun n => (((approx hT h n).memLp_int hB).toLp : Lp ℝ 2 P)) atTop
      (𝓝 (integral hB T ⟨_, process_mem hB hT h⟩)) := by
  simp_rw [← integral_cls hB]
  refine ((integral hB T).continuous.tendsto _).comp (tendsto_subtype_rng.2 ?_)
  exact approx_tendsto_Lp hB hT h

end Arche.Lessons.Processes.ItoProcesses
