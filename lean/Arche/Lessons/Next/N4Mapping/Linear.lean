import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Tactic

/-!
Films of continuous linear functions. The norm on the space of these functions lets only films pass,
but for the space of square summable sequences it does not let every film pass.
-/

namespace Arche.Lessons.Next.N4Mapping.Linear
open Set Filter Topology OnePoint

section
variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The topology of the norm lets every film of continuous linear functions pass. -/
def EveryLinearFilm : Prop :=
  ∀ (Z : Type) [TopologicalSpace Z] (a : Z → E →L[ℝ] ℝ),
    (Continuous fun p : E × Z => a p.2 p.1) → Continuous a

/-- The topology of the norm lets only films of continuous linear functions pass. -/
def OnlyLinearFilms : Prop :=
  ∀ (Z : Type) [TopologicalSpace Z] (a : Z → E →L[ℝ] ℝ),
    Continuous a → Continuous fun p : E × Z => a p.2 p.1

variable {E}

/-- The norm of `φ` is the least upper bound of `|φ x|` for `‖x‖ ≤ 1`. -/
theorem norm_isLUB (φ : E →L[ℝ] ℝ) : IsLUB {r | ∃ x, ‖x‖ ≤ 1 ∧ r = |φ x|} ‖φ‖ := by
  refine ⟨?_, fun C hC => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact φ.unit_le_opNorm x hx
  · have h : ∀ x, ‖x‖ ≤ 1 → |φ x| ≤ C := fun x hx => hC ⟨x, hx, rfl⟩
    have C0 : 0 ≤ C := (abs_nonneg _).trans (h 0 (by simp))
    refine φ.opNorm_le_bound C0 fun x => ?_
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · have n := norm_pos_iff.mpr hx
      have := h (‖x‖⁻¹ • x) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n.ne'])
      rw [map_smul, smul_eq_mul, abs_mul, abs_inv, abs_norm, inv_mul_le_iff₀ n] at this
      rw [Real.norm_eq_abs]; linarith

/-- Step 1: the estimate for the evaluation. -/
theorem estimate (x x₀ : E) (φ φ₀ : E →L[ℝ] ℝ) :
    |φ x - φ₀ x₀| ≤ ‖φ - φ₀‖ * ‖x‖ + ‖φ₀‖ * ‖x - x₀‖ := by
  have e : φ x - φ₀ x₀ = (φ - φ₀) x + φ₀ (x - x₀) := by
    rw [sub_apply, map_sub]; ring
  rw [e]
  exact (abs_add_le _ _).trans (add_le_add ((φ - φ₀).le_opNorm x) (φ₀.le_opNorm (x - x₀)))

/-- Step 1: the evaluation is continuous. -/
theorem evaluation_continuous : Continuous fun p : E × (E →L[ℝ] ℝ) => p.2 p.1 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x₀, φ₀⟩
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun p => estimate p.1 x₀ p.2 φ₀) ?_
  have c : Continuous fun p : E × (E →L[ℝ] ℝ) => ‖p.2 - φ₀‖ * ‖p.1‖ + ‖φ₀‖ * ‖p.1 - x₀‖ := by
    fun_prop
  simpa using c.tendsto (x₀, φ₀)

/-- Step 1: so the norm lets only films pass. -/
theorem only_films : OnlyLinearFilms E := fun _ _ _ ha =>
  evaluation_continuous.comp (continuous_fst.prodMk (ha.comp continuous_snd))

/-- Step 3: a tent `max(0, 2 - r ‖y - p‖)` is not a linear function. -/
theorem tent_not_linear (p : E) (r : ℝ) (φ : E →L[ℝ] ℝ) :
    ¬ ∀ y, φ y = max 0 (2 - r * ‖y - p‖) := by
  intro h
  have h1 := h p
  have h2 := h (-p)
  rw [sub_self, norm_zero, mul_zero, sub_zero, max_eq_right zero_le_two] at h1
  rw [map_neg, h1] at h2
  have := le_max_left 0 (2 - r * ‖-p - p‖)
  linarith

end

/-- The space of all real sequences with `∑ x_n² < ∞`. The numbering starts with `0`. -/
abbrev Ell2 : Type := lp (fun _ : ℕ => ℝ) 2

theorem ell2_mem (u : ℕ → ℝ) : (∃ x : Ell2, ⇑x = u) ↔ Summable fun n => u n ^ 2 := by
  have key : Memℓp u 2 ↔ Summable fun n => u n ^ 2 := by
    rw [memℓp_gen_iff (by norm_num)]
    simp
  exact ⟨fun ⟨x, e⟩ => key.mp (e ▸ lp.memℓp x), fun h => ⟨⟨u, key.mpr h⟩, rfl⟩⟩

theorem ell2_norm (x : Ell2) : ‖x‖ ^ 2 = ∑' n, x n ^ 2 := by
  have := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) x
  simpa using this

theorem coord_le (x : Ell2) (n : ℕ) : |x n| ≤ ‖x‖ := lp.norm_apply_le_norm (by norm_num) x n

/-- The coordinate `φ_n(x) = x_n`. -/
noncomputable def coord (n : ℕ) : Ell2 →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x => x n
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 fun x => by rw [one_mul]; exact coord_le x n

theorem coord_apply (n : ℕ) (x : Ell2) : coord n x = x n := rfl

/-- The coordinate `φ_n`, and `φ_∞ = 0`. -/
noncomputable def family (z : OnePoint ℕ) : Ell2 →L[ℝ] ℝ := z.elim 0 coord

theorem family_infty : family ∞ = 0 := rfl
theorem family_coe (n : ℕ) : family n = coord n := rfl

/-- The neighbourhoods of `∞` are the sets that contain `∞` and almost all `n`. -/
theorem nhds_infty (s : Set (OnePoint ℕ)) :
    s ∈ 𝓝 (∞ : OnePoint ℕ) ↔ ∞ ∈ s ∧ {n : ℕ | (n : OnePoint ℕ) ∉ s}.Finite := by
  rw [nhds_infty_eq, mem_sup, mem_map, mem_pure, coclosedCompact_eq_cocompact, cocompact_eq_cofinite,
    mem_cofinite, and_comm]
  rfl

/-- Each number `n` is an open point of the parameter space. -/
theorem isOpen_point (n : ℕ) : IsOpen {(n : OnePoint ℕ)} := by
  have := isOpenEmbedding_coe.isOpenMap {n} (isOpen_discrete _)
  rwa [image_singleton] at this

/-- Step 2: the coordinates form a film. -/
theorem family_film : Continuous fun p : Ell2 × OnePoint ℕ => family p.2 p.1 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x, z⟩
  induction z using OnePoint.rec with
  | coe n =>
    -- `{n}` is open and `φ_n` is continuous
    refine ((coord n).continuous.comp continuous_fst).continuousAt.congr ?_
    filter_upwards [prod_mem_nhds univ_mem ((isOpen_point n).mem_nhds rfl)]
    rintro ⟨y, w⟩ ⟨-, hw⟩
    obtain rfl : w = n := hw
    rfl
  | infty =>
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    -- almost all coordinates of `x` are smaller than `ε / 2`
    have small : ∀ᶠ n in cofinite, |x n| < ε / 2 := by
      have s := ((ell2_mem x).mp ⟨x, rfl⟩).tendsto_cofinite_zero
      filter_upwards [s.eventually_lt_const (show 0 < (ε / 2) ^ 2 by positivity)] with n hn
      exact abs_lt_of_sq_lt_sq hn (by positivity)
    have W : {z : OnePoint ℕ | ∀ n : ℕ, z = n → |x n| < ε / 2} ∈ 𝓝 (∞ : OnePoint ℕ) := by
      rw [nhds_infty]
      refine ⟨fun n h => absurd h (infty_ne_coe n), (eventually_cofinite.mp small).subset ?_⟩
      intro n hn h
      exact hn fun m e => OnePoint.coe_injective e ▸ h
    filter_upwards [prod_mem_nhds (Metric.ball_mem_nhds x (half_pos hε)) W]
    rintro ⟨y, w⟩ ⟨hy, hw⟩
    change dist (family w y) 0 < ε
    rw [dist_zero_right, Real.norm_eq_abs]
    induction w using OnePoint.rec with
    | infty => simpa [family_infty] using hε
    | coe n =>
      have h1 : |x n| < ε / 2 := hw n rfl
      have h2 : ‖y - x‖ < ε / 2 := by rwa [← dist_eq_norm]
      have h3 : |y n - x n| ≤ ‖y - x‖ := coord_le (y - x) n
      have h4 := abs_add_le (x n) (y n - x n)
      rw [add_sub_cancel] at h4
      change |y n| < ε
      linarith

/-- Step 2: the norm of each coordinate is `1`. -/
theorem coord_norm (n : ℕ) : ‖coord n‖ = 1 := by
  refine le_antisymm (LinearMap.mkContinuous_norm_le _ zero_le_one _) ?_
  let e : Ell2 := lp.single 2 n (1 : ℝ)
  have h := (coord n).le_opNorm e
  have n1 : ‖e‖ = 1 := by rw [lp.norm_single (by norm_num)]; exact norm_one
  have v : coord n e = 1 := lp.single_apply_self (E := fun _ : ℕ => ℝ) 2 n 1
  rw [v, n1, mul_one, norm_one] at h
  exact h

/-- Step 2: the path of the coordinates is not continuous for the norm. -/
theorem family_not_continuous : ¬ Continuous family := by
  intro h
  have W := (Metric.tendsto_nhds.mp (h.tendsto ∞)) 1 one_pos
  have fin := ((nhds_infty _).mp W).2
  refine infinite_univ (fin.subset fun n _ => ?_)
  change ¬ dist (family n) (family ∞) < 1
  rw [family_coe, family_infty, dist_zero_right, coord_norm]
  exact lt_irrefl _

/-- Certifies `x.top.mapping.linear.solution`. -/
theorem solution :
    -- (a)
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E],
      (∀ φ : E →L[ℝ] ℝ, IsLUB {r | ∃ x, ‖x‖ ≤ 1 ∧ r = |φ x|} ‖φ‖) ∧
      (Continuous fun p : E × (E →L[ℝ] ℝ) => p.2 p.1) ∧
      ∀ (Z : Type) [TopologicalSpace Z] (a : Z → E →L[ℝ] ℝ),
        Continuous a → Continuous fun p : E × Z => a p.2 p.1) ∧
    -- (b)
    ((∀ u : ℕ → ℝ, (∃ x : Ell2, ⇑x = u) ↔ Summable fun n => u n ^ 2) ∧
      (∀ x : Ell2, ‖x‖ ^ 2 = ∑' n, x n ^ 2) ∧
      (∀ (n : ℕ) x, family n x = x n) ∧ family ∞ = 0 ∧
      (∀ n : ℕ, IsOpen {(n : OnePoint ℕ)}) ∧
      (∀ s : Set (OnePoint ℕ), s ∈ 𝓝 (∞ : OnePoint ℕ) ↔
        ∞ ∈ s ∧ {n : ℕ | (n : OnePoint ℕ) ∉ s}.Finite) ∧
      (Continuous fun p : Ell2 × OnePoint ℕ => family p.2 p.1) ∧ ¬ Continuous family) ∧
    -- (c)
    ((∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E], OnlyLinearFilms E) ∧
      ¬ EveryLinearFilm Ell2 ∧
      ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (p : E) (r : ℝ) (φ : E →L[ℝ] ℝ),
        ¬ ∀ y, φ y = max 0 (2 - r * ‖y - p‖)) :=
  ⟨fun _ _ _ => ⟨norm_isLUB, evaluation_continuous, only_films⟩,
    ⟨ell2_mem, ell2_norm, fun _ _ => rfl, rfl, isOpen_point, nhds_infty, family_film,
      family_not_continuous⟩,
    fun _ _ _ => only_films, fun h => family_not_continuous (h _ family family_film),
    fun _ _ _ => tent_not_linear⟩

end Arche.Lessons.Next.N4Mapping.Linear
