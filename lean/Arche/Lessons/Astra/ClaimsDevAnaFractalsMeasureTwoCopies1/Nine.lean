import Arche.Lessons.Fractals.Mass
import Arche.Lessons.Fractals.Words
import Mathlib.Topology.Instances.CantorSet

open MeasureTheory MeasureTheory.Measure Set Metric Filter
open scoped ENNReal NNReal Topology
open Arche.Lessons.Fractals Arche.Lessons.Fractals.Words
namespace Arche.Lessons.Astra.ClaimsDevAnaFractalsMeasureTwoCopies1.Nine
noncomputable section

def point (a : ℕ → Fin 9) : ℝ := Real.ofDigits (fun i => (a i).castSucc)

def E := range point

lemma continuous_point : Continuous point :=
  Real.continuous_ofDigits.comp (continuous_pi fun i =>
    (continuous_of_discreteTopology (f := fun b : Fin 9 => b.castSucc)).comp
      (continuous_apply i))

lemma closed : IsClosed E := (isCompact_range continuous_point).isClosed

lemma near {a b : ℕ → Fin 9} {n : ℕ} (h : pre a n = pre b n) :
    |point a - point b| ≤ (10 ^ n : ℝ)⁻¹ := by
  simpa only [show (9 + 1 : ℕ) = 10 by rfl, Nat.cast_ofNat, point] using Real.abs_ofDigits_sub_ofDigits_le (n := n)
    (x := fun i => (a i).castSucc) (y := fun i => (b i).castSucc)
    fun i hi => by simp [eq_of_pre h i hi]

def code (a : ℕ → Fin 9) : ℕ → ℕ
  | 0 => 0
  | n+1 => 10 * code a n + (a n).val

lemma code_inj {a b : ℕ → Fin 9} {n : ℕ} (he : code a n = code b n) :
    pre a n = pre b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [code, code] at he
    rw [pre, pre, ih (by omega), show a n = b n by omega]

lemma code_eq (a : ℕ → Fin 9) (n : ℕ) :
    ∑ i ∈ Finset.range n, Real.ofDigitsTerm (fun i => (a i).castSucc) i =
      (code a n : ℝ) * (10 ^ n : ℝ)⁻¹ := by
  induction n with
  | zero => simp [code]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, code, Real.ofDigitsTerm, pow_succ]
    simp only [Fin.val_castSucc, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, pow_succ]
    field_simp
    ring

lemma span (a : ℕ → Fin 9) (n : ℕ) :
    (code a n : ℝ) * (10 ^ n : ℝ)⁻¹ ≤ point a ∧
      point a ≤ ((code a n : ℝ) + 1) * (10 ^ n : ℝ)⁻¹ := by
  rw [point, Real.ofDigits_eq_sum_add_ofDigits _ n, code_eq]
  push_cast
  have p : (0 : ℝ) ≤ (10 ^ n)⁻¹ := by positivity
  have t1 := mul_nonneg p (Real.ofDigits_nonneg fun j => (a (j + n)).castSucc)
  have t2 := mul_le_mul_of_nonneg_left (Real.ofDigits_le_one fun j => (a (j + n)).castSucc) p
  constructor <;> linarith

lemma gap (a b : ℕ → Fin 9) (n : ℕ)
    (h : edist (point a) (point b) < ENNReal.ofReal ((10 ^ n : ℝ)⁻¹)) :
    code a n ≤ code b n + 1 := by
  by_contra hi
  have he : (code b n : ℝ) + 2 ≤ code a n := by exact_mod_cast (show code b n + 2 ≤ code a n by omega)
  have hmul := mul_le_mul_of_nonneg_right he (show (0 : ℝ) ≤ (10 ^ n)⁻¹ by positivity)
  rw [edist_dist, Real.dist_eq, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at h
  linarith [le_abs_self (point a - point b), (span a n).1, (span b n).2]

/-- `s = ln 9 / ln 10`. -/
def s : ℝ≥0 := ⟨Real.log 9 / Real.log 10, by positivity⟩

lemma ten_rpow : (10 : ℝ) ^ (s : ℝ) = 9 := by
  change (10 : ℝ) ^ (Real.log 9 / Real.log 10) = 9
  have : Real.log 10 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [Real.rpow_def_of_pos (by norm_num), mul_div_cancel₀ _ this, Real.exp_log (by norm_num)]

lemma s_pos : 0 < (s : ℝ) := div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))

lemma pow_scale (n : ℕ) : ((10 ^ n : ℝ)⁻¹) ^ (s : ℝ) = (9 ^ n : ℝ)⁻¹ := by
  rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
    mul_comm, Real.rpow_mul (by norm_num), ten_rpow, Real.rpow_natCast]

/-- The bound from above: `9ⁿ` intervals with the length `10⁻ⁿ`. -/
theorem upper : μH[s] E ≤ 1 := by
  have lim : Tendsto (fun n : ℕ => ENNReal.ofReal ((10 ^ n : ℝ)⁻¹)) atTop (𝓝 0) := by
    simpa [inv_pow] using ENNReal.tendsto_ofReal
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (10 : ℝ)⁻¹) (by norm_num) (by norm_num))
  have small (n : ℕ) (w : List (Fin 9)) :
      ediam (point '' {a | pre a n = w}) ≤ ENNReal.ofReal ((10 ^ n : ℝ)⁻¹) := by
    refine ediam_le ?_
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rw [edist_dist, Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal (near (ha.trans hb.symm))
  have h := hausdorffMeasure_le_liminf_sum (s : ℝ) E _ lim
    (fun n (w : words (Fin 9) n) => point '' {a | pre a n = w}) (.of_forall fun n w => small n w)
    (.of_forall fun n => by
      unfold E
      rintro _ ⟨a, rfl⟩
      exact mem_iUnion.mpr ⟨⟨pre a n, mem_words.mpr (length_pre a n)⟩, a, rfl, rfl⟩)
  refine h.trans (liminf_le_of_le (h := fun b hb => ?_))
  obtain ⟨n, hn⟩ := hb.exists
  refine hn.trans ((Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal ((9 ^ n : ℝ)⁻¹))
    fun w _ => ?_).trans_eq ?_)
  · rw [← pow_scale, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (NNReal.coe_nonneg s)]
    gcongr; exact small n w
  · rw [Finset.card_univ, Fintype.card_coe, card_words, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity)]
    simp

/-- The bound from below, by the measure that gives `9⁻ⁿ` to each interval of the `n`-th step. -/
theorem lower : (18 : ℝ≥0∞)⁻¹ ≤ μH[s] E := by
  obtain ⟨P, _, total, cyl⟩ := exists_measure (D := (Fin 9)) (fun w => (9 ^ w.length : ℝ≥0∞)⁻¹)
    (fun w => by
      simp only [List.length_cons, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, pow_succ, Nat.cast_ofNat]
      rw [ENNReal.mul_inv (by simp) (by simp), mul_left_comm,
        ENNReal.mul_inv_cancel (by norm_num) (by simp), mul_one])
    (by simp)
  let μ := P.map point
  have mp : Measurable point := continuous_point.measurable
  have mass : μ E = 1 := by
    rw [Measure.map_apply mp closed.measurableSet, E, preimage_range, total]
    simp
  -- a set of diameter below `10⁻ⁿ` meets at most two intervals of the `n`-th step
  have one (U : Set ℝ) (hU : IsClosed U) (n : ℕ) (hd : ediam U < ENNReal.ofReal ((10 ^ n : ℝ)⁻¹)) :
      μ U ≤ (9 ^ n : ℝ≥0∞)⁻¹ + (9 ^ n : ℝ≥0∞)⁻¹ := by
    rw [Measure.map_apply mp hU.measurableSet]
    rcases (point ⁻¹' U).eq_empty_or_nonempty with h | ⟨a, ha⟩
    · simp [h]
    let box (a : ℕ → Fin 9) := {b | pre b n = pre a n}
    have box_mass (a : ℕ → Fin 9) : P (box a) = (9 ^ n : ℝ≥0∞)⁻¹ := by
      simpa only [length_pre] using cyl (pre a n)
    by_cases hh : ∃ b ∈ point ⁻¹' U, code b n ≠ code a n
    · obtain ⟨b,hb,ab⟩ := hh
      have close : ∀ x ∈ point ⁻¹' U, ∀ y ∈ point ⁻¹' U, code x n ≤ code y n + 1 :=
        fun x hx y hy => gap x y n ((edist_le_ediam_of_mem (show point x ∈ U from hx) (show point y ∈ U from hy)).trans_lt hd)
      have sub : point ⁻¹' U ⊆ box a ∪ box b := by
        intro c hc
        have : code c n = code a n ∨ code c n = code b n := by
          have := close a ha c hc
          have := close c hc a ha
          have := close b hb c hc
          have := close c hc b hb
          have := close a ha b hb
          have := close b hb a ha
          omega
        exact this.imp code_inj code_inj
      exact (measure_mono sub).trans ((measure_union_le _ _).trans_eq (by rw [box_mass,box_mass]))
    · have sub : point ⁻¹' U ⊆ box a := fun c hc => code_inj (by
        by_contra ne
        exact hh ⟨c,hc,ne⟩)
      exact (measure_mono sub).trans ((box_mass a).le.trans le_self_add)
  have point0 (U : Set ℝ) (hU : IsClosed U) (h0 : ediam U = 0) : μ U = 0 := by
    have lim : Tendsto (fun n : ℕ => (9 ^ n : ℝ≥0∞)⁻¹) atTop (𝓝 0) := by
      simp [ENNReal.inv_pow]
    have lim' : Tendsto (fun n : ℕ => (9 ^ n : ℝ≥0∞)⁻¹ + (9 ^ n : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
      by simpa using lim.add lim
    exact nonpos_iff_eq_zero.mp (ge_of_tendsto' lim' fun n => one U hU n (by
      rw [h0]; exact ENNReal.ofReal_pos.mpr (by positivity)))
  have growth : ∀ U : Set ℝ, IsClosed U → ediam U ≤ ((1/10 : ℝ≥0) : ℝ≥0∞) →
      μ U ≤ ((18 : ℝ≥0) : ℝ≥0∞) * ediam U ^ (s : ℝ) := by
    intro U hU hd
    rcases eq_or_ne (ediam U) 0 with h0 | h0
    · simp [point0 U hU h0]
    have fin : ediam U ≠ ∞ := ne_top_of_le_ne_top ENNReal.coe_ne_top hd
    have pos : 0 < diam U := ENNReal.toReal_pos h0 fin
    have le : diam U ≤ 1/10 := by
      have := ENNReal.toReal_mono ENNReal.coe_ne_top hd
      simpa [diam] using this
    -- `10⁻ⁿ⁻¹ ≤ |U| < 10⁻ⁿ`
    obtain ⟨n, h1, h2⟩ : ∃ n : ℕ, (10 ^ (n+1) : ℝ)⁻¹ ≤ diam U ∧ diam U < (10 ^ n : ℝ)⁻¹ := by
      classical
      have ex : ∃ n : ℕ, (10 ^ (n+1) : ℝ)⁻¹ ≤ diam U := by
        obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one pos (show (10 : ℝ)⁻¹ < 1 by norm_num)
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
    have real : (9 ^ n : ℝ)⁻¹ ≤ 9 * diam U ^ (s : ℝ) := by
      calc (9 ^ n : ℝ)⁻¹ = ((10 ^ n : ℝ)⁻¹) ^ (s : ℝ) := (pow_scale n).symm
        _ ≤ (10 * diam U) ^ (s : ℝ) := by
          gcongr
          rw [pow_succ, mul_inv] at h1
          linarith
        _ = _ := by rw [Real.mul_rpow (by norm_num) pos.le, ten_rpow]
    have real2 : (9 ^ n : ℝ)⁻¹ + (9 ^ n : ℝ)⁻¹ ≤ 18 * diam U ^ (s : ℝ) := by linarith
    have := ENNReal.ofReal_le_ofReal real2
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_rpow_of_nonneg pos.le (NNReal.coe_nonneg s), ← eU,
      ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)] at this
    simpa using this
  have h := (Mass.mass μ closed.measurableSet (by simp [mass]) (by simp [mass]) s 18
    (by norm_num) (1/10) (by norm_num) growth).1
  simpa [mass] using h

theorem certificate : (18 : ℝ≥0∞)⁻¹ ≤ μH[Real.log 9 / Real.log 10] E ∧
    μH[Real.log 9 / Real.log 10] E ≤ 1 ∧
    dimH E = ENNReal.ofReal (Real.log 9 / Real.log 10) := by
  refine ⟨lower, upper, ?_⟩
  have h0 : μH[s] E ≠ 0 := ((by simp : (0 : ℝ≥0∞) < 18⁻¹).trans_le lower).ne'
  have := dimH_of_hausdorffMeasure_ne_zero_ne_top h0 (upper.trans_lt ENNReal.one_lt_top).ne
  rw [this]
  exact (ENNReal.ofReal_coe_nnreal (p := s)).symm

end
end Arche.Lessons.Astra.ClaimsDevAnaFractalsMeasureTwoCopies1.Nine
