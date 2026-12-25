import Arche.Lessons.First.W5Linearise.Partials

/-!
# Derivatives along all lines do not make a derivative

The function that is `1` on the parabola `y = x²` without the origin and `0` elsewhere, on
`ℝ² = Fin 2 → ℝ`.
-/

open Set Filter Topology

namespace Arche.Lessons.First.W5Linearise.FalseDirections

/-- ana.linearise.false-directions, the claim that is refuted: the linear map `A` that gives the
derivatives along all lines through `0` is the derivative at `0`. -/
def Claim : Prop :=
  ∀ (f : (Fin 2 → ℝ) → ℝ) (A : (Fin 2 → ℝ) →ₗ[ℝ] ℝ),
    (∀ v, Tendsto (fun t : ℝ => (f (t • v) - f 0) / t) (𝓝[≠] 0) (𝓝 (A v))) →
      HasFDerivAt f (LinearMap.toContinuousLinearMap A) 0

open Classical in
/-- The ridge along the parabola. -/
noncomputable def f (v : Fin 2 → ℝ) : ℝ := if v 1 = v 0 ^ 2 ∧ v 0 ≠ 0 then 1 else 0

theorem f_zero : f 0 = 0 := by simp [f]

/-! ## Along every line -/

/-- For `t ≠ 0` the point `tv` lies on the ridge only if `p ≠ 0` and `t = q / p²`. -/
theorem on_ridge {v : Fin 2 → ℝ} {t : ℝ} (ht : t ≠ 0) :
    ((t • v) 1 = (t • v) 0 ^ 2 ∧ (t • v) 0 ≠ 0) ↔ v 0 ≠ 0 ∧ t = v 1 / v 0 ^ 2 := by
  simp only [Pi.smul_apply, smul_eq_mul, mul_ne_zero_iff]
  constructor
  · rintro ⟨h, -, hp⟩
    refine ⟨hp, (eq_div_iff (pow_ne_zero 2 hp)).mpr (mul_left_cancel₀ ht ?_)⟩
    linear_combination -h
  · rintro ⟨hp, h⟩
    refine ⟨?_, ht, hp⟩
    have := (eq_div_iff (pow_ne_zero 2 hp)).mp h
    linear_combination -t * this

/-- So `f(tv) = 0` for all `t ≠ 0` close to `0`. -/
theorem eventually_zero (v : Fin 2 → ℝ) : ∀ᶠ t in 𝓝[≠] (0 : ℝ), f (t • v) = 0 := by
  have off : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ≠ v 1 / v 0 ^ 2 := by
    by_cases h : v 1 / v 0 ^ 2 = 0
    · rw [h]; exact eventually_mem_nhdsWithin
    · exact eventually_nhdsWithin_of_eventually_nhds (isOpen_ne.eventually_mem (Ne.symm h))
  filter_upwards [off, eventually_mem_nhdsWithin] with t h1 h2
  exact ite_eq_right fun h => h1 ((on_ridge h2).mp h).2

/-- The linear map `A = 0` gives the limit along every line. -/
theorem along_lines (v : Fin 2 → ℝ) :
    Tendsto (fun t : ℝ => (f (t • v) - f 0) / t) (𝓝[≠] 0) (𝓝 ((0 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ) v)) :=
  tendsto_const_nhds.congr' ((eventually_zero v).mono fun t h => by simp [h, f_zero])

/-! ## Not differentiable -/

/-- The points `(1/n, 1/n²)` tend to `0`. -/
theorem points_tendsto : Tendsto (fun n : ℕ => ![1 / (n : ℝ), 1 / (n : ℝ) ^ 2]) atTop (𝓝 0) := by
  have h := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  refine tendsto_pi_nhds.mpr fun i => ?_
  fin_cases i
  · exact h
  · simpa using h.pow 2

theorem at_points {n : ℕ} (hn : 1 ≤ n) : f ![1 / (n : ℝ), 1 / (n : ℝ) ^ 2] = 1 := by
  have : (n : ℝ) ≠ 0 := by positivity
  simp [f, this]

theorem not_continuousAt : ¬ ContinuousAt f 0 := by
  intro h
  have h1 := h.tendsto.comp points_tendsto
  rw [f_zero] at h1
  have h2 : Tendsto (f ∘ fun n : ℕ => ![1 / (n : ℝ), 1 / (n : ℝ) ^ 2]) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun n hn => (at_points hn).symm)
  exact zero_ne_one (tendsto_nhds_unique h1 h2)

/-- A differentiable function is continuous, so no linear map is a derivative of `f` at `0`. -/
theorem not_differentiable (A : (Fin 2 → ℝ) →L[ℝ] ℝ) : ¬ HasFDerivAt f A 0 :=
  fun h => not_continuousAt h.continuousAt

/-! ## Where the argument breaks -/

/-- For `v = (1, q)` with `q > 0` the largest bound for `|t|` is `q`: below it `f(tv)` is `0`,
and at `t = q` it is `1`. -/
theorem bound_is_q {q : ℝ} (hq : 0 < q) :
    (∀ t : ℝ, |t| < q → f (t • ![1, q]) = 0) ∧ f (q • ![1, q]) = 1 := by
  constructor
  · intro t ht
    by_cases h0 : t = 0
    · simp [h0, f_zero]
    · refine ite_eq_right fun h => ?_
      have := ((on_ridge h0).mp h).2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, div_one] at this
      exact absurd ht (by rw [this, abs_of_pos hq]; exact lt_irrefl q)
  · exact ite_eq_left ((on_ridge hq.ne').mpr (by simp))

/-- As `v = (1, q)` turns towards the axis the bound `q` tends to `0`: no `δ` serves all these
directions. -/
theorem no_common_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∃ t : ℝ, 0 < |t| ∧ |t| < δ ∧ f (t • ![1, q]) = 1 := by
  obtain ⟨q, q0, hq⟩ := exists_between (lt_min hδ one_pos)
  exact ⟨q, q0, hq.trans_le (min_le_right _ _), q, by simpa using q0.ne',
    by rw [abs_of_pos q0]; exact hq.trans_le (min_le_left _ _), (bound_is_q q0).2⟩

/-- The definition of the derivative asks for one `δ` for all directions `v` of length `1`, so
for a limit that is uniform in `v`. -/
theorem uniform_in_directions (g : (Fin 2 → ℝ) → ℝ) (A : (Fin 2 → ℝ) →L[ℝ] ℝ) :
    HasFDerivAt g A 0 ↔ ∀ ε > 0, ∃ δ > 0, ∀ v, ‖v‖ = 1 → ∀ t : ℝ, 0 < |t| → |t| < δ →
      |(g (t • v) - g 0) / t - A v| ≤ ε := by
  have scale (v : Fin 2 → ℝ) (t ε : ℝ) (hv : ‖v‖ = 1) (ht : 0 < |t|) :
      |(g (t • v) - g 0) / t - A v| ≤ ε ↔ ‖g (0 + t • v) - g 0 - A (t • v)‖ ≤ ε * ‖t • v‖ := by
    have t0 := abs_pos.mp ht
    rw [norm_smul, hv, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, zero_add, map_smul,
      smul_eq_mul, ← div_le_iff₀ ht, ← abs_div, sub_div (g _ - g 0), mul_div_cancel_left₀ _ t0]
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  constructor
  · intro h ε he
    obtain ⟨δ, d0, hδ⟩ := Metric.eventually_nhds_iff.mp (h he)
    refine ⟨δ, d0, fun v hv t t0 ht => (scale v t ε hv t0).mpr (hδ ?_)⟩
    simpa [norm_smul, hv] using ht
  · intro h ε he
    obtain ⟨δ, d0, hδ⟩ := h ε he
    filter_upwards [Metric.ball_mem_nhds (0 : Fin 2 → ℝ) d0] with x hx
    rw [mem_ball_zero_iff] at hx
    rcases eq_or_ne x 0 with rfl | x0
    · simp
    have n0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr x0
    have a0 : 0 < |‖x‖| := by positivity
    have v1 : ‖‖x‖⁻¹ • x‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n0]
    have := (scale _ _ ε v1 a0).mp (hδ _ v1 ‖x‖ a0 (by rwa [abs_norm]))
    rwa [smul_inv_smul₀ n0] at this

/-- ana.linearise.false-directions.witness. The ridge refutes the claim, with `A = 0`. -/
theorem refuted :
    (∀ v, ∀ᶠ t in 𝓝[≠] (0 : ℝ), f (t • v) = 0) ∧
    (∀ v, Tendsto (fun t : ℝ => (f (t • v) - f 0) / t) (𝓝[≠] 0)
      (𝓝 ((0 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ) v))) ∧
    ¬ ContinuousAt f 0 ∧ (∀ A : (Fin 2 → ℝ) →L[ℝ] ℝ, ¬ HasFDerivAt f A 0) ∧ ¬ Claim :=
  ⟨eventually_zero, along_lines, not_continuousAt, not_differentiable,
    fun c => not_differentiable _ (c f 0 along_lines)⟩

end Arche.Lessons.First.W5Linearise.FalseDirections
