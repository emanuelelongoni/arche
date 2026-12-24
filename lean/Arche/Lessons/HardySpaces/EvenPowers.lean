import Arche.Lessons.HardySpaces.Series
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Trigonometric polynomials and the first step of `ana.hardy.conjugate.proof`

The conjugate function of a trigonometric polynomial, and its bound for the exponents `2k`.
-/

open MeasureTheory Filter Topology Set Complex ComplexConjugate Finset
open scoped ENNReal NNReal Real Polynomial

namespace Arche.Lessons.HardySpaces.EvenPowers
noncomputable section

/-- The coefficients of trigonometric polynomials. -/
abbrev V := ℤ →₀ ℂ

/-- The trigonometric polynomial with given coefficients. -/
def tp : V →ₗ[ℂ] (Circle → ℂ) := Finsupp.linearCombination ℂ fun (n : ℤ) (ζ : Circle) => (ζ : ℂ) ^ n

/-- The factors of the conjugate function. -/
def s (n : ℤ) : ℂ := if 0 < n then -I else if n < 0 then I else 0

/-- The coefficients of the conjugate function. -/
def J : V →ₗ[ℂ] V := Finsupp.linearCombination ℂ fun n => Finsupp.single n (s n)

lemma tp_single (n : ℤ) (a : ℂ) (ζ : Circle) : tp (Finsupp.single n a) ζ = a * (ζ : ℂ) ^ n := by
  simp [tp, Finsupp.linearCombination_single]

lemma J_single (n : ℤ) (a : ℂ) : J (Finsupp.single n a) = Finsupp.single n (a * s n) := by
  simp [J, Finsupp.linearCombination_single]

lemma tp_apply (c : V) (ζ : Circle) : tp c ζ = c.sum fun n a => a * (ζ : ℂ) ^ n := by
  simp [tp, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply]

lemma J_apply (c : V) (n : ℤ) : J c n = c n * s n := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [map_add, hf, hg, add_mul]
  | single k a =>
    rw [J_single]
    by_cases h : k = n
    · subst h; simp
    · simp [h]

lemma tp_cont (c : V) : Continuous (tp c) := by
  have : tp c = fun ζ : Circle => ∑ n ∈ c.support, c n * (ζ : ℂ) ^ n := funext fun ζ => tp_apply c ζ
  rw [this]
  exact continuous_finsetSum _ fun n _ => continuous_const.mul (Series.cont_zpow n)

lemma tp_memLp (c : V) (p : ℝ≥0∞) : MemLp (tp c) p m :=
  (tp_cont c).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The coefficient at `0` is the mean value. -/
lemma mean_tp (c : V) : ∫ ζ, tp c ζ ∂m = c 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    simp only [map_add, Pi.add_apply, add_apply]
    rw [integral_add (cont_int (tp_cont f)) (cont_int (tp_cont g)), hf, hg]
  | single k a =>
    simp_rw [tp_single]
    rw [integral_const_mul, Series.mono]
    simp [Finsupp.single_apply, eq_comm]

/-! ### The analytic polynomial `u + i ũ` -/

/-- `u + i ũ = c₀ + 2 ∑_{n>0} c_n z^n`. -/
def an : V →ₗ[ℂ] ℂ[X] :=
  Finsupp.linearCombination ℂ fun n => Polynomial.C (1 + I * s n) * Polynomial.X ^ n.toNat

lemma an_eval (c : V) (ζ : Circle) : (an c).eval (ζ : ℂ) = tp c ζ + I * tp (J c) ζ := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, Polynomial.eval_add, hf, hg, Pi.add_apply]; ring
  | single k a =>
    rw [J_single, tp_single, tp_single]
    have e : (an (Finsupp.single k a)).eval (ζ : ℂ) = a * ((1 + I * s k) * (ζ : ℂ) ^ k.toNat) := by
      simp [an, Finsupp.linearCombination_single]
    rw [e]
    rcases lt_or_ge k 0 with h | h
    · simp only [s, h, h.not_gt, ite_true, ite_false, I_mul_I]
      linear_combination (-a * (ζ : ℂ) ^ k) * I_mul_I
    · obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le h
      simp only [Int.toNat_natCast, zpow_natCast]
      ring

lemma an_zero (c : V) : (an c).eval 0 = c 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [map_add, hf, hg]
  | single k a =>
    have e : (an (Finsupp.single k a)).eval 0 = a * ((1 + I * s k) * (0 : ℂ) ^ k.toNat) := by
      simp [an, Finsupp.linearCombination_single]
    rw [e]
    rcases lt_trichotomy k 0 with h | rfl | h
    · simp [s, h, h.not_gt, h.ne]
    · simp [s]
    · simp [h.ne', (Int.lt_toNat.mpr h).ne']

/-- The mean value of an analytic polynomial is its value at `0`. -/
lemma mean_poly (P : ℂ[X]) : ∫ ζ : Circle, P.eval (ζ : ℂ) ∂m = P.eval 0 := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    rw [integral_add (cont_int (by fun_prop)) (cont_int (by fun_prop)), hp, hq]
  | monomial n a =>
    simp only [Polynomial.eval_monomial]
    have := Series.mono (n : ℤ)
    simp only [zpow_natCast, Nat.cast_eq_zero] at this
    rw [integral_const_mul, this]
    by_cases h : n = 0 <;> simp [h]

/-! ### The real part of an even power -/

lemma even_sum (f : ℕ → ℝ) (h : ∀ j, f (2 * j + 1) = 0) (k : ℕ) :
    ∑ i ∈ range (2 * k + 1), f i = ∑ j ∈ range (k + 1), f (2 * j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih, h,
      sum_range_succ _ (k + 1), add_zero]
    rfl

lemma binomials (k : ℕ) : ∑ j ∈ range k, ((2 * k).choose (2 * j) : ℝ) ≤ 4 ^ k := by
  have h : ∀ (f : ℕ → ℝ), (∀ i, 0 ≤ f i) → ∀ n, ∑ j ∈ range n, f (2 * j) ≤ ∑ i ∈ range (2 * n), f i := by
    intro f hf n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ, sum_range_succ, sum_range_succ]
      linarith [hf (2 * n + 1)]
  refine (h (fun i => ((2 * k).choose i : ℝ)) (fun i => by positivity) k).trans ?_
  have := Nat.sum_range_choose (2 * k)
  rw [sum_range_succ] at this
  have e : (∑ i ∈ range (2 * k), ((2 * k).choose i : ℝ)) + (2 * k).choose (2 * k) = 2 ^ (2 * k) := by
    exact_mod_cast this
  rw [pow_mul] at e
  norm_num at e
  linarith

lemma re_pow (u w : ℝ) (k : ℕ) : ((u + I * w : ℂ) ^ (2 * k)).re =
    ∑ j ∈ range (k + 1), (-1) ^ j * ((2 * k).choose (2 * j) : ℝ) * (u ^ (2 * (k - j)) * w ^ (2 * j)) := by
  rw [add_comm, add_pow, re_sum, even_sum]
  · refine sum_congr rfl fun j hj => ?_
    have : (I * w : ℂ) ^ (2 * j) * (u : ℂ) ^ (2 * k - 2 * j) * ((2 * k).choose (2 * j) : ℂ) =
        (((-1) ^ j * ((2 * k).choose (2 * j) : ℝ) * (u ^ (2 * (k - j)) * w ^ (2 * j)) : ℝ) : ℂ) := by
      rw [mul_pow, pow_mul I, I_sq, Nat.mul_sub]
      push_cast; ring
    rw [this, ofReal_re]
  · intro j
    have : (I * w : ℂ) ^ (2 * j + 1) * (u : ℂ) ^ (2 * k - (2 * j + 1)) * ((2 * k).choose (2 * j + 1) : ℂ) =
        (((-1) ^ j * w ^ (2 * j + 1) * u ^ (2 * k - (2 * j + 1)) * ((2 * k).choose (2 * j + 1) : ℝ) : ℝ) : ℂ) * I := by
      rw [mul_pow, pow_succ I, pow_mul I, I_sq]
      push_cast; ring
    rw [this, re_ofReal_mul, I_re, mul_zero]

variable {U W : Circle → ℝ} {k : ℕ}

/-- The inequality for the term with `j = k`. -/
lemma top_term (hU : Continuous U) (hW : Continuous W)
    (h : ∫ ζ, ((U ζ + I * W ζ : ℂ)) ^ (2 * k) ∂m = 0) :
    ∫ ζ, W ζ ^ (2 * k) ∂m ≤
      ∑ j ∈ range k, ((2 * k).choose (2 * j) : ℝ) * ∫ ζ, U ζ ^ (2 * (k - j)) * W ζ ^ (2 * j) ∂m := by
  let a j := ∫ ζ, U ζ ^ (2 * (k - j)) * W ζ ^ (2 * j) ∂m
  have a0 (j) : 0 ≤ a j := integral_nonneg fun ζ =>
    mul_nonneg ((even_two_mul _).pow_nonneg _) ((even_two_mul _).pow_nonneg _)
  have e : 0 = ∑ j ∈ range (k + 1), (-1) ^ j * ((2 * k).choose (2 * j) : ℝ) * a j := by
    have r := integral_re (μ := m) (𝕜 := ℂ) (f := fun ζ => ((U ζ + I * W ζ : ℂ)) ^ (2 * k))
      (cont_int (by fun_prop))
    rw [h] at r
    simp only [RCLike.re_eq_complex_re, zero_re, re_pow] at r
    rw [← r, integral_finsetSum _ fun j _ => cont_int (by fun_prop)]
    exact sum_congr rfl fun j _ => integral_const_mul _ _
  rw [sum_range_succ] at e
  have t : a k = ∫ ζ, W ζ ^ (2 * k) ∂m := by simp [a]
  have e' : (-1) ^ k * a k = -∑ j ∈ range k, (-1) ^ j * ((2 * k).choose (2 * j) : ℝ) * a j := by
    simp only [Nat.choose_self, Nat.cast_one, mul_one] at e
    linarith
  calc ∫ ζ, W ζ ^ (2 * k) ∂m = |(-1) ^ k * a k| := by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (a0 k), t]
    _ ≤ ∑ j ∈ range k, |(-1) ^ j * ((2 * k).choose (2 * j) : ℝ) * a j| := by
        rw [e', abs_neg]; exact abs_sum_le_sum_abs _ _
    _ = _ := sum_congr rfl fun j _ => by
        rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast,
          abs_of_nonneg (a0 j)]

/-- The norm of `L^(2k)` for a real continuous function. -/
def N (k : ℕ) (U : Circle → ℝ) : ℝ := (∫ ζ, U ζ ^ (2 * k) ∂m) ^ (1 / (2 * k) : ℝ)

lemma int_nonneg (k : ℕ) (U : Circle → ℝ) : 0 ≤ ∫ ζ, U ζ ^ (2 * k) ∂m :=
  integral_nonneg fun _ => (even_two_mul _).pow_nonneg _

lemma N_nonneg (k : ℕ) (U : Circle → ℝ) : 0 ≤ N k U := Real.rpow_nonneg (int_nonneg k U) _

lemma N_pow (hk : k ≠ 0) (U : Circle → ℝ) : N k U ^ (2 * k) = ∫ ζ, U ζ ^ (2 * k) ∂m := by
  rw [N, ← Real.rpow_natCast, ← Real.rpow_mul (int_nonneg k U)]
  have : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  push_cast
  rw [one_div_mul_cancel (by positivity), Real.rpow_one]

/-- Hölder's inequality for the products of even powers. -/
lemma holder (hU : Continuous U) (hW : Continuous W) {j : ℕ} (hj : j < k) :
    ∫ ζ, U ζ ^ (2 * (k - j)) * W ζ ^ (2 * j) ∂m ≤ N k U ^ (2 * (k - j)) * N k W ^ (2 * j) := by
  have k0 : k ≠ 0 := by omega
  rcases Nat.eq_zero_or_pos j with rfl | pos
  · simp [N_pow k0]
  have kr : (0 : ℝ) < k := by exact_mod_cast hj.pos
  have jr : (0 : ℝ) < j := by exact_mod_cast pos
  have djr : (0 : ℝ) < (k - j : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hj
  have add : ((k - j : ℕ) : ℝ) + j = k := by exact_mod_cast Nat.sub_add_cancel hj.le
  have hc : ((k : ℝ) / (k - j : ℕ)).HolderConjugate (k / j) := by
    rw [Real.holderConjugate_iff]
    refine ⟨(one_lt_div djr).mpr (by linarith), ?_⟩
    rw [inv_div, inv_div, ← add_div, add, div_self kr.ne']
  have key (X : Circle → ℝ) (i : ℕ) (hi : (0 : ℝ) < i) :
      (∫ ζ, (X ζ ^ (2 * i)) ^ ((k : ℝ) / i) ∂m) ^ (1 / ((k : ℝ) / i)) = N k X ^ (2 * i) := by
    have e (ζ) : (X ζ ^ (2 * i)) ^ ((k : ℝ) / i) = X ζ ^ (2 * k) := by
      rw [pow_mul, pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul (sq_nonneg _),
        mul_div_cancel₀ _ hi.ne', Real.rpow_natCast]
    simp_rw [e]
    rw [N, ← Real.rpow_natCast, ← Real.rpow_mul (int_nonneg k X)]
    congr 1
    push_cast
    field_simp
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := m) hc
    (f := fun ζ => U ζ ^ (2 * (k - j))) (g := fun ζ => W ζ ^ (2 * j))
    (ae_of_all _ fun ζ => (even_two_mul _).pow_nonneg _)
    (ae_of_all _ fun ζ => (even_two_mul _).pow_nonneg _)
    ((by fun_prop : Continuous fun ζ => U ζ ^ (2 * (k - j))).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    ((by fun_prop : Continuous fun ζ => W ζ ^ (2 * j)).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  rwa [key U _ djr, key W _ jr] at h

/-- `‖ũ‖ ≤ 2^k ‖u‖` for real `u` with mean value `0`. -/
lemma real_bound (hk : k ≠ 0) (hU : Continuous U) (hW : Continuous W)
    (h : ∫ ζ, ((U ζ + I * W ζ : ℂ)) ^ (2 * k) ∂m = 0) : N k W ≤ 2 ^ k * N k U := by
  have a0 := N_nonneg k U
  have b0 := N_nonneg k W
  rcases le_or_gt (N k W) (N k U) with le | lt
  · exact le.trans (le_mul_of_one_le_left a0 (one_le_pow₀ (by norm_num)))
  have bp := a0.trans_lt lt
  have h1 : N k W ^ (2 * k) ≤ 4 ^ k * (N k U ^ 2 * N k W ^ (2 * (k - 1))) := by
    rw [N_pow hk]
    refine (top_term hU hW h).trans ?_
    refine le_trans (sum_le_sum fun j hj => ?_) ((sum_mul _ _ _).symm.trans_le
      (mul_le_mul_of_nonneg_right (binomials k) (by positivity)))
    refine mul_le_mul_of_nonneg_left ((holder hU hW (mem_range.mp hj)).trans ?_) (by positivity)
    have e : 2 * (k - j) = 2 + 2 * (k - 1 - j) := by have := mem_range.mp hj; omega
    have e' : 2 * (k - 1) = 2 * (k - 1 - j) + 2 * j := by have := mem_range.mp hj; omega
    rw [e, e', pow_add, pow_add, mul_assoc]
    gcongr
  have e : 2 * k = 2 + 2 * (k - 1) := by omega
  rw [e, pow_add, ← mul_assoc] at h1
  have h2 := le_of_mul_le_mul_right h1 (by positivity)
  refine (pow_le_pow_iff_left₀ b0 (by positivity) two_ne_zero).mp (h2.trans_eq ?_)
  rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]; norm_num

/-! ### Real and imaginary parts -/

/-- The coefficients of the complex conjugate of a trigonometric polynomial. -/
def S (c : V) : V := (c.mapRange conj (map_zero _)).equivMapDomain (Equiv.neg ℤ)

@[simp] lemma S_apply (c : V) (n : ℤ) : S c n = conj (c (-n)) := by
  simp [S, Finsupp.equivMapDomain_apply]

lemma tp_S (c : V) (ζ : Circle) : tp (S c) ζ = conj (tp c ζ) := by
  induction c using Finsupp.induction_linear with
  | zero => have : S 0 = 0 := by ext; simp
            simp [this]
  | add f g hf hg =>
    have : S (f + g) = S f + S g := by ext; simp
    rw [this, map_add, map_add, Pi.add_apply, Pi.add_apply, hf, hg, map_add]
  | single k a =>
    have : S (Finsupp.single k a) = Finsupp.single (-k) (conj a) := by
      ext n
      simp only [S_apply, Finsupp.single_apply, eq_neg_iff_add_eq_zero, neg_eq_iff_add_eq_zero]
      split_ifs <;> simp
    rw [this, tp_single, tp_single, map_mul, map_zpow₀, ← Circle.coe_inv_eq_conj, Circle.coe_inv,
      inv_zpow', zpow_neg]

lemma J_S (c : V) : J (S c) = S (J c) := by
  ext n
  simp only [J_apply, S_apply, map_mul]
  congr 1
  rcases lt_trichotomy n 0 with h | rfl | h
  · simp [s, h, h.not_gt]
  · simp [s]
  · simp [s, h, h.not_gt]

lemma real_of {c : V} (h : S c = c) (ζ : Circle) : ((tp c ζ).re : ℂ) = tp c ζ :=
  conj_eq_iff_re.mp (by rw [← tp_S, h])

lemma norm_N {k : ℕ} (hk : k ≠ 0) {c : V} (h : S c = c) :
    eLpNorm (tp c) (2 * k : ℕ) m = ENNReal.ofReal (N k fun ζ => (tp c ζ).re) := by
  rw [(tp_memLp c _).eLpNorm_eq_integral_rpow_norm (by simpa using hk) (ENNReal.natCast_ne_top _), N]
  congr 2
  · refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
    simp only [ENNReal.toReal_natCast, Real.rpow_natCast]
    rw [← real_of h, norm_real, Real.norm_eq_abs, (even_two_mul k).pow_abs, ofReal_re]
  · simp

lemma mean_le (c : V) {p : ℝ≥0∞} (hp : 1 ≤ p) : ‖c 0‖ₑ ≤ eLpNorm (tp c) p m := by
  rw [← mean_tp]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  rw [← eLpNorm_one_eq_lintegral_eNorm (tp_cont c).aestronglyMeasurable]
  exact eLpNorm_le_eLpNorm_of_exponent_le hp

/-- Real values and mean value `0`. -/
lemma step_a {k : ℕ} (hk : k ≠ 0) {c : V} (h : S c = c) (h0 : c 0 = 0) :
    eLpNorm (tp (J c)) (2 * k : ℕ) m ≤ 2 ^ k * eLpNorm (tp c) (2 * k : ℕ) m := by
  have h' : S (J c) = J c := by rw [← J_S, h]
  rw [norm_N hk h, norm_N hk h']
  have e : (2 : ℝ≥0∞) ^ k = ENNReal.ofReal (2 ^ k) := by
    rw [ENNReal.ofReal_pow (by norm_num)]; simp
  rw [e, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (real_bound hk (continuous_re.comp (tp_cont c))
    (continuous_re.comp (tp_cont (J c))) ?_)
  simp_rw [real_of h, real_of h', ← an_eval, ← Polynomial.eval_pow]
  rw [mean_poly, Polynomial.eval_pow, an_zero, h0, zero_pow (by simpa using hk)]

/-- Real values. -/
lemma step_b {k : ℕ} (hk : k ≠ 0) {c : V} (h : S c = c) :
    eLpNorm (tp (J c)) (2 * k : ℕ) m ≤ 2 ^ k * (2 * eLpNorm (tp c) (2 * k : ℕ) m) := by
  let c' := c - Finsupp.single 0 (c 0)
  have J' : J c' = J c := by simp [c', map_sub, J_single, s]
  have r0 : conj (c 0) = c 0 := by
    have := DFunLike.congr_fun h 0
    simpa using this
  have S' : S c' = c' := by
    ext n
    have := DFunLike.congr_fun h n
    simp only [S_apply] at this
    simp only [c', S_apply, sub_apply, map_sub, this, Finsupp.single_apply]
    by_cases hn : n = 0
    · subst hn; simp [r0]
    · simp [hn]
  rw [← J']
  refine (step_a hk S' (by simp [c'])).trans (mul_le_mul_right ?_ _)
  have e : tp c' = tp c - fun _ => c 0 := by
    funext ζ; simp [c', map_sub, tp_single]
  have p1 : (1 : ℝ≥0∞) ≤ (2 * k : ℕ) := by exact_mod_cast (by omega : 1 ≤ 2 * k)
  rw [e, two_mul (eLpNorm _ _ _)]
  refine (eLpNorm_sub_le (f := tp c) (g := fun _ => c 0) p1).trans
    (add_le_add_right ?_ _)
  rw [eLpNorm_const _ (by simpa using hk) (NeZero.ne m)]
  simpa using mean_le c p1

/-- Step 1: part (a) for the exponents `2k`, with the constant `4 · 2^k`. -/
theorem even_exponent {k : ℕ} (hk : k ≠ 0) (c : V) :
    eLpNorm (tp (J c)) (2 * k : ℕ) m ≤ (4 * 2 ^ k : ℝ≥0) * eLpNorm (tp c) (2 * k : ℕ) m := by
  let a := (1 / 2 : ℂ) • (c + S c)
  let b := (-I / 2 : ℂ) • (c - S c)
  have Sa : S a = a := by ext n; simp [a, add_comm, map_ofNat]
  have Sb : S b = b := by ext n; simp [b, map_ofNat]; ring
  have e : c = a + I • b := by
    ext n
    simp only [a, b, add_apply, smul_apply, sub_apply, smul_eq_mul]
    linear_combination ((c n - S c n) / 2) * I_mul_I
  have p1 : (1 : ℝ≥0∞) ≤ (2 * k : ℕ) := by exact_mod_cast (by omega : 1 ≤ 2 * k)
  have ra (ζ) : tp a ζ = ((tp c ζ).re : ℂ) := by
    simp only [a, map_smul, map_add, Pi.smul_apply, Pi.add_apply, tp_S, smul_eq_mul, add_conj]
    push_cast; ring
  have rb (ζ) : tp b ζ = ((tp c ζ).im : ℂ) := by
    simp only [b, map_smul, map_sub, Pi.smul_apply, Pi.sub_apply, tp_S, smul_eq_mul, sub_conj]
    push_cast
    linear_combination (-((tp c ζ).im : ℂ)) * I_mul_I
  have la : eLpNorm (tp a) (2 * k : ℕ) m ≤ eLpNorm (tp c) (2 * k : ℕ) m :=
    eLpNorm_mono (tp_cont a).aestronglyMeasurable fun ζ => by
      rw [ra, norm_real]; exact abs_re_le_norm _
  have lb : eLpNorm (tp b) (2 * k : ℕ) m ≤ eLpNorm (tp c) (2 * k : ℕ) m :=
    eLpNorm_mono (tp_cont b).aestronglyMeasurable fun ζ => by
      rw [rb, norm_real]; exact abs_im_le_norm _
  have Je : tp (J c) = tp (J a) + I • tp (J b) := by
    conv_lhs => rw [e]
    simp only [map_add, map_smul]
  rw [Je]
  refine (eLpNorm_add_le p1).trans ?_
  rw [eLpNorm_const_smul]
  have la' := (step_b hk Sa).trans (mul_le_mul_right (mul_le_mul_right la 2) (2 ^ k))
  have lb' := (step_b hk Sb).trans (mul_le_mul_right (mul_le_mul_right lb 2) (2 ^ k))
  refine (add_le_add la' (mul_le_mul_right lb' _)).trans_eq ?_
  have i1 : ‖I‖ₑ = 1 := by rw [← ofReal_norm, norm_I, ENNReal.ofReal_one]
  rw [i1]
  push_cast
  ring

end
end Arche.Lessons.HardySpaces.EvenPowers
