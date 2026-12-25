import Arche.Lessons.First.W5Linearise.Partials

/-!
# A discontinuous function with partial derivatives everywhere

The function `xy / (x² + y²)`, with the value `0` at the origin, on `ℝ² = Fin 2 → ℝ`.
-/

open Set Filter Topology

namespace Arche.Lessons.First.W5Linearise.FalsePartials

open Partials (HasPartialAt hasPartialAt_iff e)

/-- ana.linearise.false-partials, the claim that is refuted. -/
def Claim : Prop :=
  ∀ f : (Fin 2 → ℝ) → ℝ, (∀ x i, ∃ w, HasPartialAt f i x w) → Continuous f

open Classical in
/-- The function that sees only the angle. -/
noncomputable def f (v : Fin 2 → ℝ) : ℝ := if v = 0 then 0 else v 0 * v 1 / (v 0 ^ 2 + v 1 ^ 2)

/-- In Lean `0 / 0 = 0`, so the quotient gives the right value at the origin too. -/
theorem f_eq (v : Fin 2 → ℝ) : f v = v 0 * v 1 / (v 0 ^ 2 + v 1 ^ 2) := by
  by_cases h : v = 0 <;> simp [f, h]

theorem f_zero : f 0 = 0 := by simp [f]

/-- The denominator has no zero away from the origin. -/
theorem denominator {v : Fin 2 → ℝ} (h : v ≠ 0) : v 0 ^ 2 + v 1 ^ 2 ≠ 0 := by
  intro q
  refine h (funext fun i => ?_)
  fin_cases i
  · change v 0 = 0
    exact (pow_eq_zero_iff two_ne_zero).mp (by linarith [sq_nonneg (v 0), sq_nonneg (v 1)])
  · change v 1 = 0
    exact (pow_eq_zero_iff two_ne_zero).mp (by linarith [sq_nonneg (v 0), sq_nonneg (v 1)])

/-! ## Partial derivatives exist everywhere -/

theorem partial_x {v : Fin 2 → ℝ} (h : v ≠ 0) :
    HasPartialAt f 0 v (v 1 * (v 1 ^ 2 - v 0 ^ 2) / (v 0 ^ 2 + v 1 ^ 2) ^ 2) := by
  have key : HasDerivAt (fun t : ℝ => f (v + t • e 0))
      (v 1 * (v 1 ^ 2 - v 0 ^ 2) / (v 0 ^ 2 + v 1 ^ 2) ^ 2) 0 := by
    have h0 : HasDerivAt (fun t : ℝ => v 0 + t) 1 0 := (hasDerivAt_id 0).const_add _
    have h1 := (h0.mul_const (v 1)).div ((h0.pow 2).add_const (v 1 ^ 2))
      (by simpa using denominator h)
    convert h1 using 1
    · funext t; simp [f_eq]
    · simp; ring
  simpa using hasPartialAt_iff.mpr key

theorem partial_y {v : Fin 2 → ℝ} (h : v ≠ 0) :
    HasPartialAt f 1 v (v 0 * (v 0 ^ 2 - v 1 ^ 2) / (v 0 ^ 2 + v 1 ^ 2) ^ 2) := by
  have key : HasDerivAt (fun t : ℝ => f (v + t • e 1))
      (v 0 * (v 0 ^ 2 - v 1 ^ 2) / (v 0 ^ 2 + v 1 ^ 2) ^ 2) 0 := by
    have h0 : HasDerivAt (fun t : ℝ => v 1 + t) 1 0 := (hasDerivAt_id 0).const_add _
    have h1 := (h0.const_mul (v 0)).div ((h0.pow 2).const_add (v 0 ^ 2))
      (by simpa using denominator h)
    convert h1 using 1
    · funext t; simp [f_eq]
    · simp; ring
  simpa using hasPartialAt_iff.mpr key

/-- On both axes `f` is `0`. -/
theorem on_axes (i : Fin 2) (t : ℝ) : f (t • e i) = 0 := by
  fin_cases i <;> simp [f_eq]

/-- Both partial derivatives at the origin are `0`. -/
theorem partial_origin (i : Fin 2) : HasPartialAt f i 0 0 := by
  simp [HasPartialAt, on_axes, f_zero]

theorem partials_exist (v : Fin 2 → ℝ) (i : Fin 2) : ∃ w, HasPartialAt f i v w := by
  by_cases h : v = 0
  · exact ⟨0, h ▸ partial_origin i⟩
  · fin_cases i
    · exact ⟨_, partial_x h⟩
    · exact ⟨_, partial_y h⟩

/-! ## Not continuous -/

theorem on_diagonal {x : ℝ} (hx : x ≠ 0) : f ![x, x] = 1 / 2 := by
  simp only [f_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp
  norm_num

theorem not_continuousAt : ¬ ContinuousAt f 0 := by
  intro h
  have path : Tendsto (fun x : ℝ => ![x, x]) (𝓝[≠] 0) (𝓝 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds (tendsto_pi_nhds.mpr fun i => ?_)
    fin_cases i <;> exact tendsto_id
  have h1 := h.tendsto.comp path
  rw [f_zero] at h1
  have h2 : Tendsto (f ∘ fun x : ℝ => ![x, x]) (𝓝[≠] 0) (𝓝 (1 / 2)) :=
    tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun x hx => (on_diagonal hx).symm)
  have := tendsto_nhds_unique h1 h2
  norm_num at this

/-- On the ray with the angle `φ` the value is `cos φ sin φ = sin 2φ / 2`. -/
theorem on_ray (φ : ℝ) {r : ℝ} (hr : 0 < r) :
    f ![r * Real.cos φ, r * Real.sin φ] = Real.cos φ * Real.sin φ ∧
      Real.cos φ * Real.sin φ = 1 / 2 * Real.sin (2 * φ) := by
  constructor
  · have d : (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2 = r ^ 2 := by
      linear_combination r ^ 2 * Real.cos_sq_add_sin_sq φ
    simp only [f_eq, Matrix.cons_val_zero, Matrix.cons_val_one, d]
    field_simp
  · rw [Real.sin_two_mul]; ring

/-- Opposite rays have the same constant. -/
theorem opposite (v : Fin 2 → ℝ) : f (-v) = f v := by simp [f_eq]

/-! ## Where the argument breaks -/

/-- `∂ₓf(0,y) = 1/y` for `y ≠ 0`. -/
theorem partial_on_axis {y : ℝ} (hy : y ≠ 0) : HasPartialAt f 0 ![0, y] (1 / y) := by
  have h : (![0, y] : Fin 2 → ℝ) ≠ 0 := fun q => hy (by simpa using congrFun q 1)
  convert partial_x h using 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp
  ring

/-- The partial derivative `∂ₓf` is not bounded on any ball around the origin. -/
theorem unbounded {p : (Fin 2 → ℝ) → ℝ} (hp : ∀ v, HasPartialAt f 0 v (p v)) {δ : ℝ}
    (hδ : 0 < δ) (M : ℝ) : ∃ v, ‖v‖ < δ ∧ M < |p v| := by
  obtain ⟨y, y0, hy⟩ := exists_between (show 0 < min δ (1 / (|M| + 1)) by positivity)
  refine ⟨![0, y], ?_, ?_⟩
  · refine (pi_norm_lt_iff hδ).mpr fun i => ?_
    fin_cases i
    · simpa using hδ
    · simpa [abs_of_pos y0] using hy.trans_le (min_le_left _ _)
  · rw [(hp _).unique (partial_on_axis y0.ne'), abs_of_pos (by positivity)]
    have h1 := hy.trans_le (min_le_right _ _)
    have h2 : |M| + 1 < 1 / y := (lt_one_div y0 (by positivity)).mp h1
    linarith [le_abs_self M]

/-- So `∂ₓf` is not continuous at the origin, and the theorem on partial derivatives does not
apply. -/
theorem partial_not_continuousAt {p : (Fin 2 → ℝ) → ℝ} (hp : ∀ v, HasPartialAt f 0 v (p v)) :
    ¬ ContinuousAt p 0 := by
  intro h
  obtain ⟨δ, d0, hδ⟩ := Metric.eventually_nhds_iff.mp
    (h.abs.eventually (gt_mem_nhds (lt_add_one |p 0|)))
  obtain ⟨v, hv, hM⟩ := unbounded hp d0 (|p 0| + 1)
  exact lt_asymm hM (hδ (by simpa using hv))

/-- ana.linearise.false-partials.witness. The function `xy / (x² + y²)` refutes the claim. -/
theorem refuted :
    (∀ v i, ∃ w, HasPartialAt f i v w) ∧ (∀ i, HasPartialAt f i 0 0) ∧
    (∀ x : ℝ, x ≠ 0 → f ![x, x] = 1 / 2) ∧ ¬ ContinuousAt f 0 ∧ ¬ Claim :=
  ⟨partials_exist, partial_origin, fun _ => on_diagonal, not_continuousAt,
    fun c => not_continuousAt (c f partials_exist).continuousAt⟩

end Arche.Lessons.First.W5Linearise.FalsePartials
