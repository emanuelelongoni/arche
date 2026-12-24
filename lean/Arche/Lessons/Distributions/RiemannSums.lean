import Arche.Lessons.Distributions.Partial
import Mathlib.Data.Pi.Interval
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
open Set Filter MeasureTheory Metric
open scoped Topology
open Arche.Lessons.Distributions.Partial
namespace Arche.Lessons.Distributions.RiemannSums

/-!
# Riemann sums over the points `hk`, `k ∈ ℤⁿ`

For Step 2 of `ana.distributions.smoothing.proof`: `hⁿ ∑_k g(hk)` differs from `∫ g` by at most the
oscillation of `g` over distances `≤ Ch` times the volume of a fixed compact set.
-/

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord n E]

/-- The point `hk = ∑ h k_i e_i`. -/
noncomputable def node (h : ℝ) (k : Fin n → ℤ) : E := ∑ i, (h * k i) • (e i : E)

/-- The `k ∈ ℤⁿ` for which `x` lies in the cell `h(k + [0,1)ⁿ)`. -/
noncomputable def index (h : ℝ) (x : E) : Fin n → ℤ := fun i => ⌊coord i x / h⌋

/-- The cell `h(k + [0,1)ⁿ)`. -/
def cell (h : ℝ) (k : Fin n → ℤ) : Set E := {x | index h x = k}

lemma coord_node (h : ℝ) (k : Fin n → ℤ) (i : Fin n) : coord i (node h k : E) = h * k i := by
  simp [node, map_sum, coord_e]

/-- The diameter of a cell is at most `h ∑ |e_i|`. -/
lemma norm_sub_node_le {h : ℝ} (hh : 0 < h) (x : E) :
    ‖x - node h (index h x)‖ ≤ h * ∑ i, ‖(e i : E)‖ := by
  have : x - node h (index h x) = ∑ i, (h * Int.fract (coord i x / h)) • (e i : E) := by
    rw [sub_eq_iff_eq_add, node, ← Finset.sum_add_distrib]
    conv_lhs => rw [← sum_coord x]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← add_smul]
    congr 1
    rw [Int.fract, index, mul_sub, mul_div_cancel₀ _ hh.ne', sub_add_cancel]
  rw [this, Finset.mul_sum]
  refine norm_sum_le_of_le _ fun i _ => ?_
  rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hh.le (Int.fract_nonneg _))]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hh.le (Int.fract_lt_one _).le)
    (norm_nonneg _)

variable [FiniteDimensional ℝ E]

lemma coord_continuous (i : Fin n) : Continuous (coord i : E → ℝ) :=
  (LinearMap.toContinuousLinearMap (coord i)).continuous

/-- Only finitely many points `hk` lie in a compact set. -/
lemma finite_nodes {h : ℝ} (hh : 0 < h) {K : Set E} (hK : IsCompact K) :
    {k : Fin n → ℤ | (node h k : E) ∈ K}.Finite := by
  choose B hB using fun i : Fin n => hK.exists_bound_of_continuousOn (coord_continuous i).continuousOn
  refine (Set.finite_Icc (fun i => ⌊-(B i / h)⌋) (fun i => ⌈B i / h⌉)).subset fun k hk => ?_
  have (i : Fin n) : |(k i : ℝ)| ≤ B i / h := by
    have := hB i _ hk
    rw [coord_node, Real.norm_eq_abs, abs_mul, abs_of_pos hh] at this
    rwa [le_div_iff₀' hh]
  constructor <;> intro i
  · exact Int.cast_le.1 ((Int.floor_le _).trans (abs_le.1 (this i)).1)
  · exact Int.cast_le.1 ((abs_le.1 (this i)).2.trans (Int.le_ceil _))

variable [MeasureSpace E] [BorelSpace E]

lemma measurable_cell (h : ℝ) (k : Fin n → ℤ) : MeasurableSet (cell h k : Set E) := by
  have : Measurable (index h : E → Fin n → ℤ) := measurable_pi_iff.2 fun i =>
    Int.measurable_floor.comp ((coord_continuous i).measurable.div_const h)
  exact this (measurableSet_singleton k)

/-- The volume of the cell `[0,1)ⁿ`. It is `1` in `ℝⁿ`; see `cellVol_euclidean`. -/
noncomputable def cellVol (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord n E]
    [MeasureSpace E] : ℝ := (volume : Measure E).real (cell 1 (0 : Fin n → ℤ))

/-- The Riemann sum `hⁿ ∑_{k ∈ ℤⁿ} g(hk)`. For a basis that is not orthonormal the volume of the
cell `[0,1)ⁿ` is a further factor. -/
noncomputable def riemann (h : ℝ) (g : E → ℂ) : ℂ :=
  ((h ^ n * cellVol E : ℝ) : ℂ) * ∑ᶠ k : Fin n → ℤ, g (node h k)

variable [(volume : Measure E).IsAddHaarMeasure]

lemma volume_cell {h : ℝ} (hh : 0 < h) (k : Fin n → ℤ) :
    (volume : Measure E).real (cell h k) = h ^ n * cellVol E := by
  have e : (cell h k : Set E) = (fun x => x + -node h k) ⁻¹' ((h⁻¹ • ·) ⁻¹' cell 1 0) := by
    ext x
    simp only [cell, mem_ofPred_eq, mem_preimage, funext_iff, index, map_smul, map_add, map_neg,
      coord_node, smul_eq_mul, div_one, Pi.zero_apply]
    refine forall_congr' fun i => ?_
    rw [show h⁻¹ * (coord i x + -(h * k i)) = coord i x / h - k i by field_simp; ring,
      Int.floor_sub_intCast, sub_eq_zero]
  have hd : Module.finrank ℝ E = n := by
    simpa using Module.finrank_eq_card_basis (Coord.basis (E := E))
  rw [e, measureReal_def, measure_preimage_add_right, Measure.addHaar_preimage_smul _ (by positivity),
    ENNReal.toReal_mul, hd, ENNReal.toReal_ofReal (abs_nonneg _), cellVol, measureReal_def,
    inv_pow, inv_inv, abs_of_pos (by positivity)]

omit [BorelSpace E] in
lemma volume_cell_lt (h : ℝ) (hh : 0 < h) (k : Fin n → ℤ) :
    (volume : Measure E) (cell h k) < ⊤ := by
  have := FiniteDimensional.proper_real E
  refine (measure_mono fun x hx => ?_).trans_lt
    (isCompact_closedBall (node h k : E) (h * ∑ i, ‖(e i : E)‖)).measure_lt_top
  rw [mem_closedBall, dist_eq_norm]
  have hx : index h x = k := hx
  rw [← hx]; exact norm_sub_node_le hh x

/-- The Riemann sum is the integral of the step function `x ↦ g(hk)` for `x` in the cell of `hk`. -/
lemma riemann_eq {h : ℝ} (hh : 0 < h) {g : E → ℂ} {K : Set E} (hK : IsCompact K)
    (h0 : ∀ x ∉ K, g x = 0) :
    Integrable (fun x : E => g (node h (index h x))) ∧
      riemann h g = ∫ x : E, g (node h (index h x)) := by
  let F := (finite_nodes (E := E) hh hK).toFinset
  have hF (k : Fin n → ℤ) (hk : k ∉ F) : g (node h k) = 0 := h0 _ fun H => hk (by simpa [F] using H)
  have e : (fun x : E => g (node h (index h x))) =
      fun x => ∑ k ∈ F, (cell h k).indicator (fun _ => g (node h k)) x := by
    ext x
    by_cases hx : index h x ∈ F
    · rw [Finset.sum_eq_single_of_mem _ hx fun k _ hk => indicator_of_notMem
        (s := (cell h k : Set E)) (fun H => hk (show index h x = k from H).symm) _]
      rw [indicator_of_mem (show x ∈ (cell h (index h x) : Set E) from rfl)]
    · rw [hF _ hx, Finset.sum_eq_zero]
      intro k hk
      exact indicator_of_notMem (s := (cell h k : Set E)) (fun H => hx ((show index h x = k from H) ▸ hk)) _
  have hi (k : Fin n → ℤ) : Integrable ((cell h k : Set E).indicator fun _ => g (node h k)) :=
    (integrable_indicator_iff (measurable_cell (E := E) h k)).2
      (integrableOn_const (volume_cell_lt (E := E) h hh k).ne)
  rw [e]
  refine ⟨integrable_finsetSum _ fun k _ => hi k, ?_⟩
  rw [integral_finsetSum _ fun k _ => hi k, riemann,
    finsum_eq_sum_of_support_subset (s := F) _ fun k hk => by
      by_contra H; exact hk (hF k H), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_indicator (measurable_cell h k), setIntegral_const, volume_cell hh, Complex.real_smul]

/-- The compact set outside of which all the step functions with `h ≤ 1` are `0`. -/
noncomputable def wide (K : Set E) : Set E := cthickening (∑ i, ‖(e i : E)‖) K

/-- The error of the Riemann sums is at most the oscillation of `g` times a fixed volume. -/
theorem riemann_sub_le {h : ℝ} (hh : 0 < h) (h1 : h ≤ 1) {g : E → ℂ} (hg : Continuous g)
    {K : Set E} (hK : IsCompact K) (h0 : ∀ x ∉ K, g x = 0) {η : ℝ}
    (hη : ∀ x x' : E, ‖x - x'‖ ≤ h * ∑ i, ‖(e i : E)‖ → ‖g x' - g x‖ ≤ η) :
    ‖riemann h g - ∫ x, g x‖ ≤ η * (volume : Measure E).real (wide K) := by
  have := FiniteDimensional.proper_real E
  obtain ⟨i1, e1⟩ := riemann_eq hh hK h0
  have i2 : Integrable g := hg.integrable_of_hasCompactSupport (HasCompactSupport.intro hK h0)
  have cW : IsCompact (wide K) := hK.cthickening
  have S0 : 0 ≤ ∑ i, ‖(e i : E)‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have off (x : E) (hx : x ∉ wide K) : g (node h (index h x)) - g x = 0 := by
    rw [h0 x fun H => hx (self_subset_cthickening _ H), h0 _ fun H => hx ?_, sub_zero]
    refine mem_cthickening_of_dist_le _ _ _ _ H ?_
    rw [dist_eq_norm]
    exact (norm_sub_node_le hh x).trans (mul_le_of_le_one_left S0 h1)
  rw [e1, ← integral_sub i1 i2, ← setIntegral_eq_integral_of_forall_compl_eq_zero off]
  exact norm_setIntegral_le_of_norm_le_const cW.measure_lt_top fun x _ =>
    hη x _ (norm_sub_node_le hh x)

/-- For functions `g_y` that are `0` outside of one compact set and uniformly continuous, uniformly in
`y`, the Riemann sums converge to the integrals, uniformly in `y`. -/
theorem tendsto_riemann {Y : Type*} {g : Y → E → ℂ} {K : Set E} (hK : IsCompact K)
    (hg : ∀ y, Continuous (g y)) (h0 : ∀ y, ∀ x ∉ K, g y x = 0)
    (hu : ∀ η : ℝ, 0 < η → ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x x', ‖x - x'‖ ≤ δ → ∀ y,
      ‖g y x' - g y x‖ ≤ η) :
    TendstoUniformly (fun (j : ℕ) y => riemann (1 / ((j : ℝ) + 1)) (g y)) (fun y => ∫ x, g y x)
      atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro η hη
  let S := ∑ i, ‖(e i : E)‖
  have S0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => norm_nonneg _
  let V := (volume : Measure E).real (wide K)
  have V0 : 0 ≤ V := measureReal_nonneg
  obtain ⟨δ, h, hδ⟩ := ((hu (η / (V + 1)) (by positivity)).and self_mem_nhdsWithin).exists
  have hδ : 0 < δ := hδ
  have hj := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const
    (show 0 < δ / (S + 1) by positivity)
  filter_upwards [hj] with j hj y
  have hp : 0 < 1 / ((j : ℝ) + 1) := by positivity
  rw [dist_comm, dist_eq_norm]
  refine (riemann_sub_le hp ?_ (hg y) hK (h0 y) fun x x' hx => h x x' (hx.trans ?_) y).trans_lt ?_
  · exact (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) j])
  · calc _ ≤ δ / (S + 1) * S := mul_le_mul_of_nonneg_right hj.le S0
      _ = δ * (S / (S + 1)) := by ring
      _ ≤ δ := mul_le_of_le_one_right hδ.le ((div_le_one (by positivity)).2 (by linarith))
  · calc η / (V + 1) * V = η * (V / (V + 1)) := by ring
      _ < η * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).2 (by linarith)) hη
      _ = η := mul_one _

/-- In `ℝⁿ` with the standard basis the cell `[0,1)ⁿ` has the volume `1`. -/
lemma cellVol_euclidean (n : ℕ) : cellVol (EuclideanSpace ℝ (Fin n)) = 1 := by
  have e : (cell 1 0 : Set (EuclideanSpace ℝ (Fin n))) =
      (WithLp.ofLp) ⁻¹' (Set.pi univ fun _ : Fin n => Ico (0 : ℝ) 1) := by
    ext x
    have (i : Fin n) : coord i x = x i := by
      simp [coord, Coord.basis]
    simp [cell, index, funext_iff, this, Int.floor_eq_zero_iff]
  have h := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).measure_preimage_equiv
    (Set.pi univ fun _ : Fin n => Ico (0 : ℝ) 1)
  rw [cellVol, e, measureReal_def]
  refine (congrArg ENNReal.toReal h).trans ?_
  rw [Real.volume_pi_Ico]
  simp

/-- In `ℝ` the cell `[0,1)` has the volume `1`. -/
lemma cellVol_line : cellVol ℝ = 1 := by
  have e : (cell 1 0 : Set ℝ) = Ico 0 1 := by
    ext x
    simp [cell, index, funext_iff, coord_line, Int.floor_eq_zero_iff]
  rw [cellVol, e]; simp

end Arche.Lessons.Distributions.RiemannSums
