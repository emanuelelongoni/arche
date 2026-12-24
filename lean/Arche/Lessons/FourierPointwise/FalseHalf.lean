import Mathlib
import Arche.Lessons.FourierSeries.Fejer
import Arche.Lessons.FourierPointwise.Shared

open MeasureTheory Filter Topology
noncomputable section
open scoped Real

namespace Arche.Lessons.FourierPointwise.FalseHalf
open Shared (wave coeff)
open Arche.Lessons.FourierSeries (Fejer.band Fejer.w Fejer.W)

/-! ### Small polynomials -/

/-- Shapiro's polynomials `P_k` and `Q_k`. -/
def PQ : ℕ → (ℝ → ℂ) × (ℝ → ℂ)
  | 0 => (fun _ => 1, fun _ => 1)
  | k+1 => (fun x => (PQ k).1 x + wave (2^k) x * (PQ k).2 x,
      fun x => (PQ k).1 x - wave (2^k) x * (PQ k).2 x)

/-- `|P_k|² + |Q_k|² = 2^(k+1)`. -/
lemma parallelogram (k : ℕ) (x : ℝ) : ‖(PQ k).1 x‖ ^ 2 + ‖(PQ k).2 x‖ ^ 2 = 2 ^ (k+1) := by
  induction k with
  | zero => simp [PQ]; norm_num
  | succ k ih =>
    have h := parallelogram_law_with_norm ℂ ((PQ k).1 x) (wave (2^k) x * (PQ k).2 x)
    rw [norm_mul, Shared.wave_norm, one_mul] at h
    simp only [PQ]
    rw [pow_succ 2 (k+1), ← ih]
    linarith

/-- The frequencies of `P_k` and `Q_k` are `0, …, 2^k - 1`, with coefficients `1` or `-1`. -/
lemma signs (k : ℕ) : ∃ c d : ℕ → ℂ, (∀ j, c j = 1 ∨ c j = -1) ∧ (∀ j, d j = 1 ∨ d j = -1) ∧
    (∀ x, (PQ k).1 x = ∑ j ∈ Finset.range (2^k), c j * wave j x) ∧
    (∀ x, (PQ k).2 x = ∑ j ∈ Finset.range (2^k), d j * wave j x) := by
  induction k with
  | zero => exact ⟨fun _ => 1, fun _ => 1, by simp, by simp, by simp [PQ], by simp [PQ]⟩
  | succ k ih =>
    obtain ⟨c, d, hc, hd, h1, h2⟩ := ih
    have glue (g : ℕ → ℂ) (x : ℝ) :
        ∑ j ∈ Finset.range (2^(k+1)), (if j < 2^k then c j else g (j - 2^k)) * wave j x =
          (PQ k).1 x + wave (2^k) x * ∑ j ∈ Finset.range (2^k), g j * wave j x := by
      rw [pow_succ, mul_two, Finset.sum_range_add, h1, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun j hj => by rw [ite_eq_left (Finset.mem_range.mp hj)]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
        push_cast
        rw [← Shared.wave_mul]; ring
    refine ⟨fun j => if j < 2^k then c j else d (j - 2^k),
      fun j => if j < 2^k then c j else -d (j - 2^k), fun j => ?_, fun j => ?_, fun x => ?_, fun x => ?_⟩
    · dsimp only; split_ifs
      exacts [hc j, hd _]
    · dsimp only; split_ifs
      · exact hc j
      · rcases hd (j - 2^k) with h | h <;> simp [h]
    · rw [glue d x, ← h2]; rfl
    · rw [glue (fun i => -d i) x]
      simp only [neg_mul, Finset.sum_neg_distrib, ← h2, PQ]
      ring

/-! ### Derivatives -/

/-- Fejér's kernel as a function on the line. -/
def W (n : ℕ) (t : ℝ) : ℝ := Fejer.W n (t : AddCircle (1:ℝ))

lemma W_waves (n : ℕ) (t : ℝ) : (W n t : ℂ) = ∑ m ∈ Fejer.band n, Fejer.w n m * wave m t := by
  rw [W, ← FourierSeries.Fejer.square]
  simp only [FourierSeries.Fejer.K, FourierSeries.Bessel.poly, sum_apply, smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun m _ => by rw [← Shared.wave_fourier]

lemma W_pos (n : ℕ) (t : ℝ) : 0 ≤ W n t := by unfold W Fejer.W; positivity
lemma W_cont (n : ℕ) : Continuous (W n) :=
  (FourierSeries.Fejer.contW n).comp (AddCircle.continuous_mk' 1)

/-- The integral of the kernel against a wave is the weight of the frequency. -/
lemma W_coeff (n : ℕ) (l : ℤ) : (∫ t in (0:ℝ)..1, wave (-l) t * W n t) =
    if l ∈ Fejer.band n then Fejer.w n l else 0 := by
  have e (t : ℝ) : wave (-l) t * W n t = ∑ m ∈ Fejer.band n, Fejer.w n m * wave (-l + m) t := by
    rw [W_waves, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by rw [← Shared.wave_mul]; ring
  simp only [e]
  rw [intervalIntegral.integral_finsetSum fun m _ => Continuous.intervalIntegrable (by fun_prop) _ _]
  simp only [intervalIntegral.integral_const_mul, Shared.wave_mean, neg_add_eq_zero, mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_ite_eq]

lemma W_mass {n : ℕ} (hn : 1 ≤ n) : (∫ t in (0:ℝ)..1, W n t) = 1 := by
  have h := W_coeff n 0
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  simp only [neg_zero, Shared.wave_zero, one_mul, intervalIntegral.integral_ofReal, Fejer.band,
    Finset.mem_Icc, Left.neg_nonpos_iff, Int.natCast_nonneg, and_self, ite_true, Fejer.w,
    Int.natAbs_zero, Nat.sub_zero, div_self hn'] at h
  exact_mod_cast h

/-- `p'(x) = 2πin ∫ p(x-t) e_n(t) F_n(t) dt`. -/
lemma derivative_formula {n : ℕ} (hn : 1 ≤ n) (b : ℕ → ℂ) (x : ℝ) :
    ∑ j ∈ Finset.range (n+1), b j * (2 * π * Complex.I * j * wave j x) =
      2 * π * Complex.I * n * ∫ t in (0:ℝ)..1,
        (∑ j ∈ Finset.range (n+1), b j * wave j (x-t)) * wave n t * W n t := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have cW := W_cont n
  have e (t : ℝ) : (∑ j ∈ Finset.range (n+1), b j * wave j (x-t)) * wave n t * W n t =
      ∑ j ∈ Finset.range (n+1), b j * wave j x * (wave (-((j:ℤ) - n)) t * W n t) := by
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Shared.wave_sub, show -((j:ℤ) - n) = -j + n by ring, ← Shared.wave_mul]; ring
  simp only [e]
  rw [intervalIntegral.integral_finsetSum fun m _ => Continuous.intervalIntegrable (by fun_prop) _ _,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [intervalIntegral.integral_const_mul, W_coeff,
    ite_eq_left (by simp only [Fejer.band, Finset.mem_Icc]; omega), Fejer.w,
    show n - ((j:ℤ) - n).natAbs = j by omega]
  field_simp

/-- If all frequencies lie in `0, …, n`, the derivative is at most `2πn` times the maximum;
stated for the differences of values. -/
lemma bernstein {n : ℕ} (hn : 1 ≤ n) (b : ℕ → ℂ) {p : ℝ → ℂ} {A : ℝ}
    (hp : ∀ x, p x = ∑ j ∈ Finset.range (n+1), b j * wave j x) (hA : ∀ x, ‖p x‖ ≤ A) (x y : ℝ) :
    ‖p x - p y‖ ≤ 2 * π * n * A * |x - y| := by
  let p' : ℝ → ℂ := fun x => ∑ j ∈ Finset.range (n+1), b j * (2 * π * Complex.I * j * wave j x)
  have d (x : ℝ) : HasDerivAt p (p' x) x := by
    rw [funext hp]
    refine HasDerivAt.fun_sum fun j _ => HasDerivAt.const_mul _ ?_
    have h := (((hasDerivAt_id (x : ℂ)).const_mul (2 * π * Complex.I * j : ℂ)).cexp).comp_ofReal
    simp only [id, mul_one] at h
    simp only [wave, Int.cast_natCast]
    rw [mul_comm]
    exact h
  have cW := W_cont n
  have bd (x : ℝ) : ‖p' x‖ ≤ 2 * π * n * A := by
    simp only [p']
    rw [derivative_formula hn, norm_mul]
    have e1 : ‖(2 * π * Complex.I * n : ℂ)‖ = 2 * π * n := by
      simp [abs_of_pos Real.pi_pos]
    rw [e1]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun t => A * W n t) zero_le_one
      (Eventually.of_forall fun t _ => ?_) (Continuous.intervalIntegrable (by fun_prop) _ _)).trans_eq ?_
    · rw [← hp, norm_mul, norm_mul, Shared.wave_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (W_pos n t)]
      exact mul_le_mul_of_nonneg_right (hA _) (W_pos n t)
    · rw [intervalIntegral.integral_const_mul, W_mass hn, mul_one]
  have := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (d x).hasDerivWithinAt) (fun x _ => bd x) (Set.mem_univ y) (Set.mem_univ x)
  simpa using this

/-! ### The function -/

/-- The block `f_k = 2^{-k} e_{2^k} P_k`. -/
def block (k : ℕ) (x : ℝ) : ℂ := (2 ^ k)⁻¹ * (wave (2^k) x * (PQ k).1 x)

/-- The sum of the blocks. -/
def f (x : ℝ) : ℂ := ∑' k, block k x

/-- The square root of two, so that `r^k = 2^(k/2)`. -/
abbrev r : ℝ := √2

lemma r_sq : r ^ 2 = 2 := Real.sq_sqrt (by norm_num)
lemma r_lo : (1.4 : ℝ) < r := Real.lt_sqrt_of_sq_lt (by norm_num)
lemma r_hi : r < 1.4143 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
lemma r_pow (k : ℕ) : (r ^ k) ^ 2 = 2 ^ k := by rw [← pow_mul, mul_comm, pow_mul, r_sq]

lemma P_le (k : ℕ) (x : ℝ) : ‖(PQ k).1 x‖ ≤ r ^ (k+1) := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [r_pow, ← parallelogram k x]
  linarith [sq_nonneg ‖(PQ k).2 x‖]

lemma block_le (k : ℕ) (x : ℝ) : ‖block k x‖ ≤ r * r⁻¹ ^ k := by
  have r0 : 0 < r := by linarith [r_lo]
  rw [block, norm_mul, norm_mul, Shared.wave_norm, one_mul, norm_inv, norm_pow, Complex.norm_ofNat]
  refine (mul_le_mul_of_nonneg_left (P_le k x) (by positivity)).trans_eq ?_
  rw [← r_pow k, inv_pow, pow_succ r k]; field_simp

/-- The coefficients of a block: `2^{-k}` in absolute value for `2^k ≤ n < 2^(k+1)`. -/
lemma block_coeffs (k : ℕ) : ∃ b : ℕ → ℂ,
    (∀ j, 2^k ≤ j → j < 2^(k+1) → ‖b j‖ = (2^k)⁻¹) ∧ (∀ j, j < 2^k ∨ 2^(k+1) ≤ j → b j = 0) ∧
    ∀ x, block k x = ∑ j ∈ Finset.range (2^(k+1) + 1), b j * wave j x := by
  obtain ⟨c, -, hc, -, h, -⟩ := signs k
  refine ⟨fun j => if 2^k ≤ j ∧ j < 2^(k+1) then (2^k)⁻¹ * c (j - 2^k) else 0, fun j h1 h2 => ?_,
    fun j hj => ite_eq_right (by omega), fun x => ?_⟩
  · dsimp only
    rw [ite_eq_left ⟨h1, h2⟩]
    rcases hc (j - 2^k) with h | h <;> simp [h]
  · dsimp only
    rw [Finset.sum_range_succ, ite_eq_right (by omega), zero_mul, add_zero, pow_succ, mul_two,
      Finset.sum_range_add, Finset.sum_eq_zero fun j hj => by
        rw [ite_eq_right (by have := Finset.mem_range.mp hj; omega), zero_mul], zero_add,
      block, h, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [ite_eq_left (by have := Finset.mem_range.mp hj; omega), Nat.add_sub_cancel_left]
    push_cast
    rw [← Shared.wave_mul]; ring

lemma block_lip (k : ℕ) (x y : ℝ) : ‖block k x - block k y‖ ≤ 4 * r * π * r ^ k * |x - y| := by
  have r0 : 0 < r := by linarith [r_lo]
  obtain ⟨b, -, -, h⟩ := block_coeffs k
  refine (bernstein (n := 2^(k+1)) Nat.one_le_two_pow b h (block_le k) x y).trans_eq ?_
  push_cast
  rw [pow_succ, ← r_pow k, inv_pow]; field_simp; ring

lemma block_cont (k : ℕ) : Continuous (block k) := by
  obtain ⟨b, -, -, h⟩ := block_coeffs k
  rw [funext h]; fun_prop

lemma ri : 0 < r⁻¹ ∧ r⁻¹ < 1 :=
  ⟨inv_pos.mpr (by linarith [r_lo]), inv_lt_one_of_one_lt₀ (by linarith [r_lo])⟩

lemma maj : Summable fun k : ℕ => r * r⁻¹ ^ k :=
  (summable_geometric_of_lt_one ri.1.le ri.2).mul_left r

lemma block_sum (x : ℝ) : Summable fun k => block k x :=
  Summable.of_norm_bounded maj fun k => block_le k x

lemma f_periodic : Function.Periodic f 1 := by
  intro x
  simp only [f]
  refine tsum_congr fun k => ?_
  obtain ⟨b, -, -, h⟩ := block_coeffs k
  simp only [h, Shared.wave_per _ x]

/-- The coefficients of `f` in the block with the number `k`. -/
lemma f_coeff (k m : ℕ) (h1 : 2^k ≤ m) (h2 : m < 2^(k+1)) : ‖coeff f m‖ = (2^k)⁻¹ := by
  choose b b1 b0 hb using block_coeffs
  have value (j : ℕ) : (∫ x in (0:ℝ)..1, block j x * wave (-m) x) = b j m := by
    have e (x : ℝ) : block j x * wave (-m) x =
        ∑ i ∈ Finset.range (2^(j+1)+1), b j i * wave (i + -m) x := by
      rw [hb, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by rw [← Shared.wave_mul]; ring
    simp only [e]
    rw [intervalIntegral.integral_finsetSum fun m _ => Continuous.intervalIntegrable (by fun_prop) _ _]
    simp only [intervalIntegral.integral_const_mul, Shared.wave_mean, ← sub_eq_add_neg, sub_eq_zero,
      Nat.cast_inj, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [b0 j m (Or.inr (by have := mt Finset.mem_range.mpr h; omega))]
  have s := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume) (a := 0) (b := 1)
    (F := fun j x => block j x * wave (-m) x) (f := fun x => f x * wave (-m) x)
    (fun j _ => r * r⁻¹ ^ j)
    (fun j => ((block_cont j).mul (Shared.wave_cont _)).aestronglyMeasurable)
    (fun j => Eventually.of_forall fun x _ => by
      rw [norm_mul, Shared.wave_norm, mul_one]; exact block_le j x)
    (Eventually.of_forall fun x _ => maj) intervalIntegrable_const
    (Eventually.of_forall fun x _ => (block_sum x).hasSum.mul_right _)
  simp only [value] at s
  have one := hasSum_single (f := fun j => b j m) k fun j hj => by
    refine b0 j m ?_
    rcases hj.lt_or_gt with h | h
    · exact Or.inr ((Nat.pow_le_pow_right (by norm_num) h).trans h1)
    · exact Or.inl (h2.trans_le (Nat.pow_le_pow_right (by norm_num) h))
  rw [coeff, s.unique one, b1 k m h1 h2]

/-- Each block contributes one, so the sum of the absolute values is infinite. -/
lemma not_summable : ¬ Summable fun n : ℤ => ‖coeff f n‖ := by
  intro h
  have hN : Summable fun m : ℕ => ‖coeff f (m : ℤ)‖ := h.comp_injective Nat.cast_injective
  have t := hN.hasSum.tendsto_sum_nat.comp (tendsto_pow_atTop_atTop_of_one_lt (show 1 < 2 by norm_num))
  have d := ((tendsto_add_atTop_iff_nat 1).mpr t).sub t
  have one (k : ℕ) : ∑ m ∈ Finset.range (2^(k+1)), ‖coeff f (m : ℤ)‖ -
      ∑ m ∈ Finset.range (2^k), ‖coeff f (m : ℤ)‖ = 1 := by
    rw [← Finset.sum_Ico_eq_sub _ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)),
      Finset.sum_congr rfl fun m hm => f_coeff k m (Finset.mem_Ico.mp hm).1 (Finset.mem_Ico.mp hm).2,
      Finset.sum_const, Nat.card_Ico, pow_succ, mul_two, Nat.add_sub_cancel, nsmul_eq_mul]
    push_cast
    exact mul_inv_cancel₀ (by positivity)
  simp only [Function.comp, one, sub_self] at d
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds d)

/-! ### The exponent -/

/-- The first geometric series: `∑ 2^(k/2) ≤ 4 d^(-1/2)` over the `k` with `2^k ≤ 1/d`. -/
lemma head {d : ℝ} {K : ℕ} (hK : ∀ k < K, (2:ℝ) ^ k ≤ 1 / d) :
    ∑ k ∈ Finset.range K, r ^ k ≤ 4 * √(1 / d) := by
  rcases K with _ | j
  · simp
  have hr : (1:ℝ) < r := by linarith [r_lo]
  have top : r ^ j ≤ √(1 / d) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [r_pow]; exact hK j (Nat.lt_succ_self j)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left top (by norm_num))
  rw [geom_sum_eq hr.ne', div_le_iff₀ (by linarith), pow_succ]
  have : 0 < r ^ j := by positivity
  nlinarith [r_sq, r_lo, r_hi]

/-- The second one: `∑ 2^(-k/2) ≤ 4 d^(1/2)` over the `k` with `2^k > 1/d`. -/
lemma tail {d : ℝ} (hd : 0 < d) {K : ℕ} (hK : 1 / d < (2:ℝ) ^ K) :
    ∑' i : ℕ, r⁻¹ ^ (i + K) ≤ 4 * √d := by
  have r0 : (0:ℝ) < r := by linarith [r_lo]
  have top : r⁻¹ ^ K ≤ √d := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [inv_pow, inv_pow, r_pow]
    rw [one_div] at hK
    exact (inv_lt_of_inv_lt₀ hd hK).le
  simp only [pow_add]
  rw [tsum_mul_right, tsum_geometric_of_lt_one ri.1.le ri.2]
  have : (1 - r⁻¹)⁻¹ ≤ 4 := by
    rw [inv_le_comm₀ (by linarith [ri.2]) (by norm_num)]
    have : r⁻¹ ≤ 3/4 := by
      rw [inv_le_comm₀ r0 (by norm_num)]; linarith [r_lo]
    linarith
  exact mul_le_mul this top (by have := ri.1; positivity) (by norm_num)

/-- The Hölder condition with the exponent one half. -/
lemma holder (x y : ℝ) : ‖f x - f y‖ ≤ 90 * |x - y| ^ (1/2 : ℝ) := by
  rw [← Real.sqrt_eq_rpow]
  rcases eq_or_ne x y with rfl | hxy
  · simp
  set d := |x - y| with hd'
  have hd : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hxy)
  have r0 : (0:ℝ) < r := by linarith [r_lo]
  have ex : ∃ K : ℕ, 1 / d < (2:ℝ) ^ K := pow_unbounded_of_one_lt _ (by norm_num)
  let K := Nat.find ex
  have hK : 1 / d < (2:ℝ) ^ K := Nat.find_spec ex
  have hK' : ∀ k < K, (2:ℝ) ^ k ≤ 1 / d := fun k hk => not_lt.mp (Nat.find_min ex hk)
  have small (k : ℕ) : ‖block k x - block k y‖ ≤ 2 * r * r⁻¹ ^ k := by
    refine (norm_sub_le _ _).trans ?_
    linarith [block_le k x, block_le k y]
  have sD : Summable fun k => ‖block k x - block k y‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) small
      ((summable_geometric_of_lt_one ri.1.le ri.2).mul_left (2 * r))
  rw [f, f, ← (block_sum x).tsum_sub (block_sum y)]
  refine (norm_tsum_le_tsum_norm sD).trans ?_
  rw [← sD.sum_add_tsum_nat_add K]
  have p1 : ∑ k ∈ Finset.range K, ‖block k x - block k y‖ ≤ 4 * r * π * d * (4 * √(1 / d)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (head hK') (by positivity))
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => (block_lip k x y).trans_eq (by ring)
  have p2 : ∑' k, ‖block (k+K) x - block (k+K) y‖ ≤ 2 * r * (4 * √d) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (tail hd hK) (by positivity))
    rw [← tsum_mul_left]
    exact ((summable_nat_add_iff K).mpr sD).tsum_le_tsum (fun k => small (k+K))
      (((summable_nat_add_iff (f := fun k => r⁻¹ ^ k) K).mpr
        (summable_geometric_of_lt_one ri.1.le ri.2)).mul_left _)
  have e : d * √(1 / d) = √d := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one, mul_one_div, Real.div_sqrt]
  have s0 : 0 ≤ √d := Real.sqrt_nonneg d
  have const : 16 * r * π + 8 * r ≤ 90 := by
    have := Real.pi_lt_d2
    have := Real.pi_pos
    nlinarith [r_hi, mul_le_mul r_hi.le Real.pi_lt_d2.le Real.pi_pos.le (by norm_num : (0:ℝ) ≤ 1.4143)]
  calc _ ≤ 4 * r * π * d * (4 * √(1 / d)) + 2 * r * (4 * √d) := add_le_add p1 p2
    _ = (16 * r * π + 8 * r) * √d := by linear_combination (16 * r * π) * e
    _ ≤ _ := mul_le_mul_of_nonneg_right const s0

/-- ana.fourier-pointwise.false-half.witness. The sum of the blocks with Shapiro's signs is
periodic, satisfies the Hölder condition with the exponent one half and the constant `90`, and
the sum of the absolute values of its coefficients is infinite. -/
theorem witness : Function.Periodic f 1 ∧ (∀ x y : ℝ, ‖f x - f y‖ ≤ 90 * |x - y| ^ (1/2 : ℝ)) ∧
    ¬ Summable fun n : ℤ => ‖coeff f n‖ :=
  ⟨f_periodic, holder, not_summable⟩

/-- ana.fourier-pointwise.false-half.witness. The claim with the exponent one half is false. -/
theorem falseHalf : ¬ ∀ (f : ℝ → ℂ) (L : ℝ), Function.Periodic f 1 →
    (∀ x y : ℝ, ‖f x - f y‖ ≤ L * |x - y| ^ (1/2 : ℝ)) → Summable fun n : ℤ => ‖coeff f n‖ :=
  fun h => witness.2.2 (h f 90 witness.1 witness.2.1)

end Arche.Lessons.FourierPointwise.FalseHalf
