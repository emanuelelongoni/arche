import Arche.Lessons.Brownian.Shared
import Mathlib.Probability.Process.FiniteDimensionalLaws

/-! Symmetries of Brownian motion: `prob.brownian.scaling.proof`. -/

open MeasureTheory ProbabilityTheory Filter Topology Matrix Set
open scoped ENNReal NNReal

namespace Arche.Lessons.Brownian.Scaling
open GaussianVectors Gaussian Shared

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-! ### Step 1: the vectors are Gaussian and have the right covariances -/

theorem gaussian_change (h : IsBrownian B P) {ι : Type*} [Finite ι] (u : ι → ℝ) (p q : ι → ℝ≥0) :
    IsGaussianVector (fun ω i => u i * (B (p i) ω - B (q i) ω)) P := by
  classical
  have := Fintype.ofFinite ι
  refine ((h.gaussianVector (Sum.elim p q)).mulVec
    (fromCols (diagonal u) (-diagonal u) : Matrix ι (ι ⊕ ι) ℝ)).congr (ae_of_all _ fun ω => ?_)
  ext i
  simp [Matrix.mulVec, dotProduct, diagonal_apply]
  ring

theorem covariance_change (h : IsBrownian B P) (u v : ℝ) (p q r s : ℝ≥0) :
    ∫ ω, u * (B p ω - B q ω) * (v * (B r ω - B s ω)) ∂P =
      u * v * ((min p r : ℝ≥0) - (min p s : ℝ≥0) - ((min q r : ℝ≥0) - (min q s : ℝ≥0) : ℝ)) := by
  simp_rw [← h.covariance, ← integral_sub_mul_sub (h.memLp p) (h.memLp q) (h.memLp r) (h.memLp s),
    mul_mul_mul_comm u, integral_const_mul]

/-- `prob.brownian.scaling` (a). -/
theorem shift (h : IsBrownian B P) (s : ℝ≥0) :
    IsBrownian (fun t ω => B (s + t) ω - B s ω) P := by
  refine isBrownian_iff.2 ⟨fun t => (h.measurable _).sub (h.measurable _), fun ω => by simp, ?_,
    fun m t => ?_, fun t r => ?_⟩
  · filter_upwards [h.continuous] with ω hω
    exact (hω.comp (continuous_const.add continuous_id)).sub continuous_const
  · simpa using gaussian_change h (fun _ => 1) (fun i => s + t i) fun _ => s
  · have := covariance_change h 1 1 (s + t) s (s + r) s
    simp only [one_mul] at this
    rw [this, min_add_add_left]
    simp

/-- `prob.brownian.scaling` (b). -/
theorem scale (h : IsBrownian B P) {c : ℝ} (hc : c ≠ 0) :
    IsBrownian (fun t ω => 1 / c * B ((c ^ 2).toNNReal * t) ω) P := by
  have hk : ((c ^ 2).toNNReal : ℝ) = c ^ 2 := Real.coe_toNNReal _ (sq_nonneg c)
  generalize (c ^ 2).toNNReal = k at hk
  refine isBrownian_iff.2 ⟨fun t => (h.measurable _).const_mul _, fun ω => ?_, ?_,
    fun m t => ?_, fun t r => ?_⟩
  · rw [mul_zero, h.zero, mul_zero]
  · filter_upwards [h.continuous] with ω hω
    exact continuous_const.mul (hω.comp (continuous_const.mul continuous_id))
  · simpa [h.zero] using gaussian_change h (fun _ => 1 / c) (fun i => k * t i) fun _ => 0
  · have := covariance_change h (1 / c) (1 / c) (k * t) 0 (k * r) 0
    simp only [h.zero, sub_zero] at this
    rw [this, ← mul_min]
    simp [hk]
    field_simp

/-- The inversion of time: `X_t = t B_{1/t}` for `t > 0`, and `X_0 = 0`. -/
noncomputable def inversion (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  if t = 0 then 0 else t * B (1 / t) ω

theorem inversion_eq (h : IsBrownian B P) (t : ℝ≥0) (ω : Ω) :
    inversion B t ω = t * (B (1 / t) ω - B 0 ω) := by
  rw [inversion, h.zero, sub_zero]
  split_ifs with ht
  · simp [ht]
  · rfl

theorem inversion_gaussian (h : IsBrownian B P) {ι : Type*} [Finite ι] (t : ι → ℝ≥0) :
    IsGaussianVector (fun ω i => inversion B (t i) ω) P := by
  simp_rw [inversion_eq h]
  exact gaussian_change h _ _ _

theorem inversion_covariance (h : IsBrownian B P) (s t : ℝ≥0) :
    ∫ ω, inversion B s ω * inversion B t ω ∂P = min s t := by
  simp_rw [inversion_eq h]
  rw [covariance_change h]
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  have hs' := pos_iff_ne_zero.2 hs
  have ht' := pos_iff_ne_zero.2 ht
  wlog hst : s ≤ t generalizing s t
  · rw [min_comm s, min_comm (1 / s), mul_comm (s : ℝ), min_comm (0 : ℝ≥0) (1 / t),
      min_comm (1 / s) (0 : ℝ≥0)]
    have := this t s ht hs ht' hs' (le_of_not_ge hst)
    rw [← this]
    simp
  · rw [min_eq_left hst, min_eq_right (one_div_le_one_div_of_le hs' hst)]
    have : (t : ℝ) ≠ 0 := by exact_mod_cast ht
    simp
    field_simp

/-! ### Step 2: the paths of `X` are continuous at zero -/

/-- The positive rational times. -/
abbrev Times := {q : ℚ // 0 < q}

noncomputable def Times.val (t : Times) : ℝ≥0 := Real.toNNReal (t.1 : ℝ)

theorem Times.pos (t : Times) : 0 < t.val := Real.toNNReal_pos.2 (by exact_mod_cast t.2)

/-- The functions on the positive rational numbers that tend to `0` at `0`. -/
def event : Set (Times → ℝ) :=
  ⋂ m : ℕ, ⋃ n : ℕ, ⋂ t : Times, ⋂ _ : t.val < 1 / (n + 1),
    {x | |x t| ≤ 1 / ((m : ℝ) + 1)}

theorem measurableSet_event : MeasurableSet event :=
  .iInter fun _ => .iUnion fun _ => .iInter fun t => .iInter fun _ =>
    measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply t)) measurable_const

theorem mem_event (x : Times → ℝ) : x ∈ event ↔ ∀ m : ℕ, ∃ n : ℕ, ∀ t : Times,
    t.val < 1 / (n + 1) → |x t| ≤ 1 / ((m : ℝ) + 1) := by
  simp [event]

/-- A path that is continuous at `0` lies in the event. -/
theorem event_of_continuous {f : ℝ≥0 → ℝ} (h0 : f 0 = 0) (hf : ContinuousAt f 0) :
    (fun t : Times => f t.val) ∈ event := by
  rw [mem_event]
  intro m
  have h1 : ∀ᶠ t in 𝓝 (0 : ℝ≥0), |f t| < 1 / ((m : ℝ) + 1) := by
    have : ContinuousAt (fun t => |f t|) 0 := hf.abs
    exact this.eventually (gt_mem_nhds (by simp only [h0, abs_zero]; positivity))
  obtain ⟨δ, hδ, h2⟩ := NNReal.nhds_zero_basis.mem_iff.1 h1
  obtain ⟨n, hn⟩ := NNReal.exists_nat_pos_inv_lt hδ
  refine ⟨n, fun t ht => (h2 (lt_trans (lt_of_lt_of_le ht ?_) hn.2) : |f t.val| < _).le⟩
  rw [one_div]
  exact inv_anti₀ (by exact_mod_cast hn.1) (by simp)

/-- A path in the event that is continuous for `t > 0` tends to `0` at `0`. -/
theorem continuousAt_of_event {f : ℝ≥0 → ℝ} (h0 : f 0 = 0) (hf : ∀ t, t ≠ 0 → ContinuousAt f t)
    (h : (fun t : Times => f t.val) ∈ event) : ContinuousAt f 0 := by
  rw [mem_event] at h
  rw [ContinuousAt, h0, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  obtain ⟨n, hn⟩ := h m
  have : (0 : ℝ≥0) < 1 / (n + 1) := by positivity
  filter_upwards [gt_mem_nhds this] with t ht
  rw [Real.dist_eq, sub_zero]
  refine lt_of_le_of_lt ?_ hm
  rcases eq_or_ne t 0 with rfl | h1
  · rw [h0, abs_zero]; positivity
  -- Otherwise `|f|` is larger than `1/(m+1)` at a rational time near `t`.
  by_contra! h2
  have ev : ∀ᶠ s in 𝓝 t, 1 / ((m : ℝ) + 1) < |f s| ∧ s < 1 / (n + 1) ∧ 0 < s :=
    ((hf t h1).abs.eventually (lt_mem_nhds h2)).and
      ((gt_mem_nhds ht).and (lt_mem_nhds (pos_iff_ne_zero.2 h1)))
  obtain ⟨l, u, ⟨h3, h4⟩, h5⟩ := (mem_nhds_iff_exists_Ioo_subset' ⟨0, pos_iff_ne_zero.2 h1⟩
    ⟨t + 1, by simp⟩).1 ev
  obtain ⟨q, -, hq⟩ := NNReal.lt_iff_exists_rat_btwn l u |>.1 (h3.trans h4)
  obtain ⟨h6, h7, h8⟩ := h5 hq
  exact (hn ⟨q, by exact_mod_cast Real.toNNReal_pos.1 h8⟩ h7).not_gt h6

/-- On the positive rational times `X` and `B` have the same distribution, since the vectors
`(X_{t_1}, …, X_{t_k})` and `(B_{t_1}, …, B_{t_k})` have. -/
theorem same_law (h : IsBrownian B P) :
    P.map (fun ω (t : Times) => inversion B t.val ω) = P.map fun ω (t : Times) => B t.val ω := by
  have := h.isProbabilityMeasure
  have m1 (t : Times) : Measurable (inversion B t.val) := by
    rw [show inversion B t.val = fun ω => (t.val : ℝ) * (B (1 / t.val) ω - B 0 ω) from
      funext (inversion_eq h _)]
    exact ((h.measurable _).sub (h.measurable _)).const_mul _
  rw [map_eq_iff_forall_finset_map_restrict_eq (measurable_pi_iff.2 m1).aemeasurable
    (measurable_pi_iff.2 fun t => h.measurable _).aemeasurable]
  intro I
  exact same_distribution (inversion_gaussian h fun t : I => t.1.val)
    (h.gaussianVector fun t : I => t.1.val) fun s t => by
      simp only [Finset.restrict]
      rw [inversion_covariance h, h.covariance]

/-- Almost surely `X_t → 0` for `t → 0`. -/
theorem inversion_continuousAt (h : IsBrownian B P) :
    ∀ᵐ ω ∂P, ContinuousAt (fun t => inversion B t ω) 0 ∧
      ∀ t, t ≠ 0 → ContinuousAt (fun t => inversion B t ω) t := by
  have m1 (t : Times) : Measurable (inversion B t.val) := by
    rw [show inversion B t.val = fun ω => (t.val : ℝ) * (B (1 / t.val) ω - B 0 ω) from
      funext (inversion_eq h _)]
    exact ((h.measurable _).sub (h.measurable _)).const_mul _
  -- For `B` the event has probability one, so it has probability one for `X`.
  have hB : ∀ᵐ x ∂P.map fun ω (t : Times) => B t.val ω, x ∈ event := by
    rw [ae_map_iff (p := fun x => x ∈ event) (measurable_pi_iff.2 fun t => h.measurable _).aemeasurable measurableSet_event]
    filter_upwards [h.continuous] with ω hω
    exact event_of_continuous (f := fun t => B t ω) (h.zero ω) hω.continuousAt
  rw [← same_law h, ae_map_iff (p := fun x => x ∈ event)
    (measurable_pi_iff.2 m1).aemeasurable measurableSet_event] at hB
  filter_upwards [hB, h.continuous] with ω h1 h2
  have h3 (t : ℝ≥0) (ht : t ≠ 0) : ContinuousAt (fun t => inversion B t ω) t := by
    simp_rw [inversion_eq h, one_div]
    exact NNReal.continuous_coe.continuousAt.mul
      ((h2.continuousAt.comp (continuousAt_inv₀ ht)).sub continuousAt_const)
  exact ⟨continuousAt_of_event (by simp [inversion]) h3 h1, h3⟩

/-- `prob.brownian.scaling` (c). -/
theorem inversion_isBrownian (h : IsBrownian B P) : IsBrownian (inversion B) P := by
  refine isBrownian_iff.2 ⟨fun t => ?_, fun ω => by simp [inversion], ?_,
    fun m t => inversion_gaussian h t, inversion_covariance h⟩
  · rw [show inversion B t = fun ω => (t : ℝ) * (B (1 / t) ω - B 0 ω) from
      funext (inversion_eq h _)]
    exact ((h.measurable _).sub (h.measurable _)).const_mul _
  · filter_upwards [inversion_continuousAt h] with ω hω
    refine continuous_iff_continuousAt.2 fun t => ?_
    rcases eq_or_ne t 0 with rfl | ht
    · exact hω.1
    · exact hω.2 t ht

/-- Almost surely `B_t / t → 0` for `t → ∞`: this is `X_{1/t} → 0`. -/
theorem tendsto_div (h : IsBrownian B P) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 => B t ω / t) atTop (𝓝 0) := by
  filter_upwards [inversion_continuousAt h] with ω hω
  have h1 : Tendsto (fun t : ℝ≥0 => inversion B t⁻¹ ω) atTop (𝓝 0) := by
    have h2 : Tendsto (fun t => inversion B t ω) (𝓝 0) (𝓝 (inversion B 0 ω)) := hω.1
    rw [show inversion B 0 ω = 0 by simp [inversion]] at h2
    exact h2.comp (tendsto_inv_atTop_zero (𝕜 := ℝ≥0))
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  simp [inversion, ht.ne', div_eq_inv_mul]

/-- `prob.brownian.scaling.proof`. -/
theorem scaling (h : IsBrownian B P) :
    (∀ s, IsBrownian (fun t ω => B (s + t) ω - B s ω) P) ∧
    (∀ c : ℝ, c ≠ 0 → IsBrownian (fun t ω => 1 / c * B ((c ^ 2).toNNReal * t) ω) P) ∧
    IsBrownian (fun t ω => if t = 0 then 0 else t * B (1 / t) ω) P ∧
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 => B t ω / t) atTop (𝓝 0) :=
  ⟨shift h, fun _ => scale h, inversion_isBrownian h, tendsto_div h⟩

end Arche.Lessons.Brownian.Scaling
