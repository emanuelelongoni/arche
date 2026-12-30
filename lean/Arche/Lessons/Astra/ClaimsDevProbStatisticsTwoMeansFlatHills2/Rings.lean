import Mathlib
import Arche.Lessons.Astra.ClaimsDevProbStatisticsTwoMeansFlatHills1.Cutoff

/-! Equal drops over dyadic annuli, with corners on the intervening circles. -/

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevProbStatisticsTwoMeansFlatHills2.Rings

open MeasureTheory ProbabilityTheory Set Metric Filter
open scoped Topology ENNReal RealInnerProductSpace

set_option maxHeartbeats 600000

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def slope (j : ℕ) (x : Plane) := max 0 (min 1 (2 - ‖x‖ / 2 ^ j))
def hill (k : ℕ) (x : Plane) := (∑ j ∈ Finset.range k, slope j x) / k

lemma inside {j : ℕ} {x : Plane} (h : ‖x‖ ≤ 2 ^ j) : slope j x = 1 := by
  have t := (div_le_one (by positivity : 0 < (2 : ℝ)^j)).mpr h
  unfold slope
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

lemma outside {j : ℕ} {x : Plane} (h : 2 ^ (j+1) ≤ ‖x‖) : slope j x = 0 := by
  rw [pow_succ', ← le_div_iff₀ (by positivity)] at h
  exact max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr h))

lemma top {k : ℕ} (hk : 0 < k) {x : Plane} (h : ‖x‖ ≤ 1) : hill k x = 1 := by
  have e (j : ℕ) : slope j x = 1 := inside (h.trans (one_le_pow₀ (by norm_num)))
  simp [hill, e, hk.ne']

lemma tail {k : ℕ} {x : Plane} (h : 2 ^ k ≤ ‖x‖) : hill k x = 0 := by
  have e : ∑ j ∈ Finset.range k, slope j x = 0 :=
    Finset.sum_eq_zero fun j hj => outside
      ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Finset.mem_range.mp hj)).trans h)
  rw [hill, e, zero_div]

lemma on_ring {j k : ℕ} (hj : j < k) {x : Plane}
    (l : 2 ^ j ≤ ‖x‖) (h : ‖x‖ ≤ 2 ^ (j+1)) :
    hill k x = 1 - (j + (‖x‖ - 2 ^ j) / 2 ^ j) / k := by
  have hs : slope j x = 2 - ‖x‖ / 2 ^ j := by
    have hl := (one_le_div (by positivity : 0 < (2 : ℝ)^j)).mpr l
    rw [pow_succ', ← div_le_iff₀ (by positivity)] at h
    rw [slope, min_eq_right (by linarith), max_eq_right (by linarith)]
  have sum : ∑ i ∈ Finset.range k, slope i x =
      (k : ℝ) - j - 1 + (2 - ‖x‖ / 2 ^ j) := by
    induction k with
    | zero => omega
    | succ k ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ]
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | rfl
      · rw [ih hj', inside (h.trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj'))]
        ring
      · rw [Finset.sum_eq_zero (fun i hi => outside
          ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Finset.mem_range.mp hi)).trans l)), hs]
        ring
  have kp : (0:ℝ) < k := by exact_mod_cast Nat.zero_lt_of_lt hj
  rw [hill, sum]
  field_simp
  ring

def annulus (j : ℕ) : Set Plane := ball 0 (2 ^ (j+1)) \ closedBall 0 (2 ^ j)

lemma mem {j : ℕ} {x : Plane} : x ∈ annulus j ↔ 2 ^ j < ‖x‖ ∧ ‖x‖ < 2 ^ (j+1) := by
  simp [annulus, and_comm]

lemma on_ring_slope {j k : ℕ} (hj : j < k) {x : Plane} (hx : x ∈ annulus j) :
    ‖gradient (hill k) x‖ ^ 2 = ((k : ℝ) * 2 ^ j)⁻¹ ^ 2 := by
  obtain ⟨hl, hh⟩ := mem.mp hx
  have e : hill k =ᶠ[𝓝 x] fun y => 1 - (j + (‖y‖ - 2 ^ j) / 2 ^ j) / k := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hl,
      (isOpen_lt continuous_norm continuous_const).mem_nhds hh] with y hy hy'
    exact on_ring hj hy.le hy'.le
  have h₀ : x ≠ 0 := norm_pos_iff.mp (lt_trans (by positivity) hl)
  have dn := (contDiffAt_norm ℝ (n := 1) h₀).differentiableAt one_ne_zero
  have hd : HasFDerivAt (fun y : Plane => 1 - (j + (‖y‖ - 2 ^ j) / 2 ^ j) / k)
      (-((k : ℝ) * 2 ^ j)⁻¹ • fderiv ℝ (fun y : Plane => ‖y‖) x) x := by
    have h := (dn.hasFDerivAt.sub_const (2 ^ j)).const_smul (-((k : ℝ) * 2 ^ j)⁻¹)
    convert h.const_add (1 - (j : ℝ) / k) using 1
    ext y
    simp [div_eq_mul_inv]
    ring
  have eq : ‖gradient (hill k) x‖ = ‖fderiv ℝ (hill k) x‖ := by
    rw [← toDual_gradient]
    exact ((InnerProductSpace.toDual ℝ Plane).norm_map _).symm
  rw [eq, e.fderiv_eq, hd.fderiv, norm_smul, norm_fderiv_norm dn, mul_one, Real.norm_eq_abs, sq_abs, neg_sq]

def piece (k j : ℕ) := (annulus j).indicator fun _ => ((k : ℝ) * 2 ^ j)⁻¹ ^ 2

lemma zero_near {x : Plane} {k : ℕ} {a : ℝ}
    (h : hill k =ᶠ[𝓝 x] fun _ => a) : ‖gradient (hill k) x‖ ^ 2 = 0 := by
  rw [← (InnerProductSpace.toDual ℝ Plane).norm_map, toDual_gradient, h.fderiv_eq]
  simp

lemma almost {k : ℕ} (hk : 0 < k) :
    ∀ᵐ x : Plane, ‖gradient (hill k) x‖ ^ 2 = ∑ j ∈ Finset.range k, piece k j x := by
  have avoid : ∀ᵐ x : Plane, ∀ j : ℕ, ‖x‖ ≠ 2 ^ j := by
    refine ae_all_iff.mpr fun j => ?_
    rw [ae_iff]
    simpa [Metric.sphere, dist_zero_right] using
      (Measure.addHaar_sphere (volume : Measure Plane) 0 ((2 : ℝ)^j))
  filter_upwards [avoid] with x hx
  by_cases a : ‖x‖ < 1
  · have eq : hill k =ᶠ[𝓝 x] fun _ => (1:ℝ) := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds a] with y hy
      exact top hk hy.le
    rw [zero_near eq]
    exact (Finset.sum_eq_zero fun j _ => indicator_of_notMem
      (fun h => (mem.mp h).1.not_ge (a.le.trans (one_le_pow₀ (by norm_num)))) _).symm
  by_cases b : 2 ^ k ≤ ‖x‖
  · have eq : hill k =ᶠ[𝓝 x] fun _ => (0:ℝ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
        (b.lt_of_ne (hx k).symm)] with y hy
      exact tail hy.le
    rw [zero_near eq]
    refine (Finset.sum_eq_zero fun j hj => ?_).symm
    apply indicator_of_notMem
    intro h
    exact (mem.mp h).2.not_ge ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (Finset.mem_range.mp hj)).trans b)
  obtain ⟨j, hl, hr⟩ := exists_nat_pow_near (le_of_not_gt a) (by norm_num : (1:ℝ) < 2)
  have hj : j < k := by
    by_contra! h
    exact b ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h).trans hl)
  have hm := mem.mpr ⟨hl.lt_of_ne (hx j).symm, hr⟩
  rw [on_ring_slope hj hm, Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj)]
  · rw [piece, indicator_of_mem hm]
  intro i _ ne
  apply indicator_of_notMem
  intro hi
  rcases ne.lt_or_gt with h | h
  · exact (mem.mp hi).2.not_ge ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h).trans hl)
  · exact (mem.mp hi).1.not_ge (hr.le.trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h))

lemma measurable (j : ℕ) : MeasurableSet (annulus j) :=
  measurableSet_ball.diff measurableSet_closedBall

lemma finite (k j : ℕ) : Integrable (piece k j) := by
  have h : volume (annulus j) < ∞ :=
    lt_of_le_of_lt (measure_mono sdiff_subset) measure_ball_lt_top
  rw [piece, integrable_indicator_iff (measurable j)]
  exact integrableOn_const h.ne

lemma price {k : ℕ} (hk : 0 < k) (j : ℕ) :
    (∫ x, piece k j x) = 3 * Real.pi / (k : ℝ) ^ 2 := by
  have h : closedBall (0 : Plane) (2 ^ j) ⊆ ball 0 (2 ^ (j+1)) :=
    closedBall_subset_ball (pow_lt_pow_right₀ (by norm_num : (1:ℝ) < 2) (Nat.lt_succ_self _))
  rw [piece, integral_indicator_const _ (measurable j), smul_eq_mul, annulus,
    measureReal_sdiff h measurableSet_closedBall]
  simp only [Measure.real, EuclideanSpace.volume_ball_fin_two, EuclideanSpace.volume_closedBall_fin_two,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ (2:ℝ) ^ j),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ (2:ℝ) ^ (j+1))]
  rw [pow_succ]
  field_simp
  ring

lemma energy {k : ℕ} (hk : 0 < k) :
    (∫ x, ‖gradient (hill k) x‖ ^ 2) = 3 * Real.pi / k := by
  rw [integral_congr_ae (almost hk), integral_finsetSum _ (fun j _ => finite k j)]
  simp only [price hk, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

open Arche.Lessons.Astra.ClaimsDevProbStatisticsTwoMeansFlatHills1.Cutoff

theorem three_prices :
    (∫ x, ‖gradient (oneDimensionalHill 40) x‖ ^ 2) = 1 / 20 ∧
    (∀ n : ℝ, 0 < n → (∫ x, ‖gradient (twoDimensionalCone n) x‖ ^ 2) = Real.pi) ∧
    (∫ x, ‖gradient (twoDimensionalCone 10) x‖ ^ 2) =
      1 * ∫ x, ‖gradient (twoDimensionalCone 1000) x‖ ^ 2 ∧
    (∀ k : ℕ, 0 < k →
      (∀ x : Plane, ‖x‖ ≤ 1 → hill k x = 1) ∧ (∀ x : Plane, 2 ^ k ≤ ‖x‖ → hill k x = 0) ∧
      (∀ j < k, ∀ x : Plane, 2 ^ j ≤ ‖x‖ → ‖x‖ ≤ 2 ^ (j+1) →
        hill k x = 1 - (j + (‖x‖ - 2 ^ j) / 2 ^ j) / k) ∧
      (∫ x, ‖gradient (hill k) x‖ ^ 2) = 3 * Real.pi / k ∧
      ((∫ x, ‖gradient (hill k) x‖ ^ 2) = Real.pi / 4 ↔ k = 12)) ∧
    (2:ℕ) ^ 12 = 4096 ∧ (∫ x, ‖gradient (hill 12) x‖ ^ 2) = Real.pi / 4 := by
  refine ⟨?_, cone_energy, ?_, ?_, by decide, ?_⟩
  · rw [hill_energy _ (by norm_num)]; norm_num
  · rw [cone_energy _ (by norm_num), cone_energy _ (by norm_num), one_mul]
  · intro k hk
    refine ⟨fun _ => top hk, fun _ => tail, fun _ h _ => on_ring h, energy hk, ?_⟩
    rw [energy hk, div_eq_div_iff (by positivity) (by norm_num)]
    constructor
    · intro e
      have h : (k : ℝ) = 12 := mul_left_cancel₀ Real.pi_pos.ne' (by linarith)
      exact_mod_cast h
    · rintro rfl; norm_num; ring
  · rw [energy (by decide)]; norm_num; ring

end Arche.Lessons.Astra.ClaimsDevProbStatisticsTwoMeansFlatHills2.Rings
