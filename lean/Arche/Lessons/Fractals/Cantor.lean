import Arche.Lessons.Fractals.Mass
import Arche.Lessons.Fractals.Words
import Mathlib.Topology.Instances.CantorSet

open MeasureTheory MeasureTheory.Measure Set Metric Filter
open scoped ENNReal NNReal Topology
open Arche.Lessons.Fractals.Words
namespace Arche.Lessons.Fractals.Cantor
noncomputable section

/-- The point `∑ 2 xₖ 3⁻ᵏ`. -/
def point (a : ℕ → Bool) : ℝ := Real.ofDigits (fun i => cond (a i) (2 : Fin 3) 0)

lemma range_point : range point = cantorSet := by
  apply Subset.antisymm
  · rintro _ ⟨a, rfl⟩; exact ofDigits_bool_to_fin_three_mem_cantorSet a
  · intro x hx
    exact ⟨cantorToBinary x, ofDigits_cantorToTernary hx⟩

lemma continuous_point : Continuous point :=
  Real.continuous_ofDigits.comp (continuous_pi fun i =>
    (continuous_of_discreteTopology (f := fun b : Bool => cond b (2 : Fin 3) 0)).comp
      (continuous_apply i))

/-- Points of one interval of the `n`-th step. -/
lemma near {a b : ℕ → Bool} {n : ℕ} (h : pre a n = pre b n) :
    |point a - point b| ≤ (3 ^ n : ℝ)⁻¹ := by
  simpa only [Nat.cast_ofNat, point] using Real.abs_ofDigits_sub_ofDigits_le (n := n)
    (x := fun i => cond (a i) (2 : Fin 3) 0) (y := fun i => cond (b i) (2 : Fin 3) 0)
    fun i hi => by simp [eq_of_pre h i hi]

/-- Different intervals of the `n`-th step have at least the distance `3⁻ⁿ`. -/
lemma far {a b : ℕ → Bool} {n : ℕ} (h : pre a n ≠ pre b n) :
    (3 ^ n : ℝ)⁻¹ ≤ |point a - point b| := by
  classical
  have ex : ∃ i, i < n ∧ a i ≠ b i := by
    by_contra! H; exact h (pre_congr H)
  let i := Nat.find ex
  obtain ⟨hi, hne⟩ : i < n ∧ a i ≠ b i := Nat.find_spec ex
  have before : ∀ j < i, a j = b j := fun j hj => by
    by_contra hj'; exact Nat.find_min ex hj ⟨hj.trans hi, hj'⟩
  have key : ∀ x y : ℕ → Bool, x i = true → y i = false → (∀ j < i, x j = y j) →
      (3 ^ (i+1) : ℝ)⁻¹ ≤ point x - point y := by
    intro x y hx hy hxy
    unfold point
    rw [Real.ofDigits_eq_sum_add_ofDigits _ (i+1), Real.ofDigits_eq_sum_add_ofDigits
      (fun j => cond (y j) (2 : Fin 3) 0) (i+1), Finset.sum_range_succ, Finset.sum_range_succ]
    have same : ∑ j ∈ Finset.range i, Real.ofDigitsTerm (fun j => cond (x j) (2 : Fin 3) 0) j =
        ∑ j ∈ Finset.range i, Real.ofDigitsTerm (fun j => cond (y j) (2 : Fin 3) 0) j :=
      Finset.sum_congr rfl fun j hj => by simp [Real.ofDigitsTerm, hxy j (Finset.mem_range.mp hj)]
    have p : (0 : ℝ) < (3 ^ (i+1))⁻¹ := by positivity
    have t1 := mul_nonneg p.le (Real.ofDigits_nonneg fun j => cond (x (j + (i+1))) (2 : Fin 3) 0)
    have t2 := mul_le_mul_of_nonneg_left
      (Real.ofDigits_le_one fun j => cond (y (j + (i+1))) (2 : Fin 3) 0) p.le
    have e1 : Real.ofDigitsTerm (fun j => cond (x j) (2 : Fin 3) 0) i = 2 * (3 ^ (i+1))⁻¹ := by
      simp [Real.ofDigitsTerm, hx]
    have e2 : Real.ofDigitsTerm (fun j => cond (y j) (2 : Fin 3) 0) i = 0 := by
      simp [Real.ofDigitsTerm, hy]
    rw [same, e1, e2]
    push_cast
    linarith
  have scale : (3 ^ n : ℝ)⁻¹ ≤ (3 ^ (i+1))⁻¹ := by
    gcongr
    · norm_num
    · exact hi
  refine scale.trans ?_
  cases ha : a i <;> cases hb : b i
  · exact (hne (ha.trans hb.symm)).elim
  · rw [abs_sub_comm]
    exact (key b a hb ha fun j hj => (before j hj).symm).trans (le_abs_self _)
  · exact (key a b ha hb before).trans (le_abs_self _)
  · exact (hne (ha.trans hb.symm)).elim

/-- `s = ln 2 / ln 3`. -/
def s : ℝ≥0 := ⟨Real.log 2 / Real.log 3, by positivity⟩

lemma three_rpow : (3 : ℝ) ^ (s : ℝ) = 2 := by
  change (3 : ℝ) ^ (Real.log 2 / Real.log 3) = 2
  have : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [Real.rpow_def_of_pos (by norm_num), mul_div_cancel₀ _ this, Real.exp_log (by norm_num)]

lemma s_pos : 0 < (s : ℝ) := div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))

lemma pow_scale (n : ℕ) : ((3 ^ n : ℝ)⁻¹) ^ (s : ℝ) = (2 ^ n : ℝ)⁻¹ := by
  rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
    mul_comm, Real.rpow_mul (by norm_num), three_rpow, Real.rpow_natCast]

/-- The bound from above: `2ⁿ` intervals with the length `3⁻ⁿ`. -/
theorem upper : μH[s] cantorSet ≤ 1 := by
  have lim : Tendsto (fun n : ℕ => ENNReal.ofReal ((3 ^ n : ℝ)⁻¹)) atTop (𝓝 0) := by
    simpa [inv_pow] using ENNReal.tendsto_ofReal
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (3 : ℝ)⁻¹) (by norm_num) (by norm_num))
  have small (n : ℕ) (w : List Bool) :
      ediam (point '' {a | pre a n = w}) ≤ ENNReal.ofReal ((3 ^ n : ℝ)⁻¹) := by
    refine ediam_le ?_
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rw [edist_dist, Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal (near (ha.trans hb.symm))
  have h := hausdorffMeasure_le_liminf_sum (s : ℝ) cantorSet _ lim
    (fun n (w : words Bool n) => point '' {a | pre a n = w}) (.of_forall fun n w => small n w)
    (.of_forall fun n => by
      rw [← range_point]
      rintro _ ⟨a, rfl⟩
      exact mem_iUnion.mpr ⟨⟨pre a n, mem_words.mpr (length_pre a n)⟩, a, rfl, rfl⟩)
  refine h.trans (liminf_le_of_le (h := fun b hb => ?_))
  obtain ⟨n, hn⟩ := hb.exists
  refine hn.trans ((Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal ((2 ^ n : ℝ)⁻¹))
    fun w _ => ?_).trans_eq ?_)
  · rw [← pow_scale, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (NNReal.coe_nonneg s)]
    gcongr; exact small n w
  · rw [Finset.card_univ, Fintype.card_coe, card_words, Fintype.card_bool, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity)]
    simp

/-- The bound from below, by the measure that gives `2⁻ⁿ` to each interval of the `n`-th step. -/
theorem lower : (2 : ℝ≥0∞)⁻¹ ≤ μH[s] cantorSet := by
  obtain ⟨P, _, total, cyl⟩ := exists_measure (D := Bool) (fun w => (2 ^ w.length : ℝ≥0∞)⁻¹)
    (fun w => by
      simp only [Fintype.sum_bool, List.length_cons, pow_succ]
      rw [ENNReal.mul_inv (by simp) (by simp), ← mul_add, ENNReal.inv_two_add_inv_two, mul_one])
    (by simp)
  let μ := P.map point
  have mp : Measurable point := continuous_point.measurable
  have mass : μ cantorSet = 1 := by
    rw [Measure.map_apply mp isClosed_cantorSet.measurableSet, ← range_point, preimage_range, total]
    simp
  -- a set of diameter below `3⁻ⁿ` meets at most one interval of the `n`-th step
  have one (U : Set ℝ) (hU : IsClosed U) (n : ℕ) (hd : ediam U < ENNReal.ofReal ((3 ^ n : ℝ)⁻¹)) :
      μ U ≤ (2 ^ n : ℝ≥0∞)⁻¹ := by
    rw [Measure.map_apply mp hU.measurableSet]
    rcases (point ⁻¹' U).eq_empty_or_nonempty with h | ⟨a, ha⟩
    · simp [h]
    have sub : point ⁻¹' U ⊆ {b | pre b (pre a n).length = pre a n} := by
      intro b hb
      by_contra hne
      rw [mem_ofPred_eq, length_pre] at hne
      have h1 := (ENNReal.ofReal_le_ofReal (far hne)).trans_eq (edist_dist (point b) (point a)).symm
      exact (h1.trans (edist_le_ediam_of_mem hb ha)).not_gt hd
    refine (measure_mono sub).trans_eq ?_
    rw [cyl, length_pre]
  have point0 (U : Set ℝ) (hU : IsClosed U) (h0 : ediam U = 0) : μ U = 0 := by
    have lim : Tendsto (fun n : ℕ => (2 ^ n : ℝ≥0∞)⁻¹) atTop (𝓝 0) := by
      simpa [ENNReal.inv_pow] using
        ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := 2⁻¹) (by simp)
    exact nonpos_iff_eq_zero.mp (ge_of_tendsto' lim fun n => one U hU n (by
      rw [h0]; exact ENNReal.ofReal_pos.mpr (by positivity)))
  have growth : ∀ U : Set ℝ, IsClosed U → ediam U ≤ ((1/3 : ℝ≥0) : ℝ≥0∞) →
      μ U ≤ ((2 : ℝ≥0) : ℝ≥0∞) * ediam U ^ (s : ℝ) := by
    intro U hU hd
    rcases eq_or_ne (ediam U) 0 with h0 | h0
    · simp [point0 U hU h0]
    have fin : ediam U ≠ ∞ := ne_top_of_le_ne_top ENNReal.coe_ne_top hd
    have pos : 0 < diam U := ENNReal.toReal_pos h0 fin
    have le : diam U ≤ 1/3 := by
      have := ENNReal.toReal_mono ENNReal.coe_ne_top hd
      simpa [diam] using this
    -- `3⁻ⁿ⁻¹ ≤ |U| < 3⁻ⁿ`
    obtain ⟨n, h1, h2⟩ : ∃ n : ℕ, (3 ^ (n+1) : ℝ)⁻¹ ≤ diam U ∧ diam U < (3 ^ n : ℝ)⁻¹ := by
      classical
      have ex : ∃ n : ℕ, (3 ^ (n+1) : ℝ)⁻¹ ≤ diam U := by
        obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one pos (show (3 : ℝ)⁻¹ < 1 by norm_num)
        refine ⟨n, le_trans ?_ hn.le⟩
        rw [inv_pow]; gcongr
        · norm_num
        · omega
      refine ⟨Nat.find ex, Nat.find_spec ex, ?_⟩
      rcases h : Nat.find ex with _ | m
      · simp only [pow_zero, inv_one]; linarith
      · exact lt_of_not_ge (Nat.find_min ex (by omega))
    have eU : ediam U = ENNReal.ofReal (diam U) := (ENNReal.ofReal_toReal fin).symm
    refine (one U hU n (by rw [eU]; exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr h2)).trans ?_
    have real : (2 ^ n : ℝ)⁻¹ ≤ 2 * diam U ^ (s : ℝ) := by
      calc (2 ^ n : ℝ)⁻¹ = ((3 ^ n : ℝ)⁻¹) ^ (s : ℝ) := (pow_scale n).symm
        _ ≤ (3 * diam U) ^ (s : ℝ) := by
          gcongr
          rw [pow_succ, mul_inv] at h1
          linarith
        _ = _ := by rw [Real.mul_rpow (by norm_num) pos.le, three_rpow]
    have := ENNReal.ofReal_le_ofReal real
    rw [ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_rpow_of_nonneg pos.le (NNReal.coe_nonneg s), ← eU,
      ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)] at this
    simpa using this
  have h := (Mass.mass μ isClosed_cantorSet.measurableSet (by simp [mass]) (by simp [mass]) s 2
    two_pos (1/3) (by norm_num) growth).1
  simpa [mass] using h

/-- ana.fractals.eg-cantor. -/
theorem cantor : (2 : ℝ≥0∞)⁻¹ ≤ μH[Real.log 2 / Real.log 3] cantorSet ∧
    μH[Real.log 2 / Real.log 3] cantorSet ≤ 1 ∧
    dimH cantorSet = ENNReal.ofReal (Real.log 2 / Real.log 3) := by
  refine ⟨lower, upper, ?_⟩
  have h0 : μH[s] cantorSet ≠ 0 := ((by simp : (0 : ℝ≥0∞) < 2⁻¹).trans_le lower).ne'
  have := dimH_of_hausdorffMeasure_ne_zero_ne_top h0 (upper.trans_lt ENNReal.one_lt_top).ne
  rw [this]
  exact (ENNReal.ofReal_coe_nnreal (p := s)).symm

end
end Arche.Lessons.Fractals.Cantor
