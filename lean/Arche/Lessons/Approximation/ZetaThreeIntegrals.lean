import Mathlib

/-! Beukers' integrals for `ζ(3)`. -/

namespace Arche.Lessons.Approximation.ZetaThreeIntegrals
open MeasureTheory Set Finset Polynomial
open scoped Nat Interval
noncomputable section

/-- The number `ζ(3) = ∑_{m ≥ 1} 1/m³`. -/
def zeta3 : ℝ := ∑' m : ℕ, 1 / ((m : ℝ) + 1) ^ 3

/-- The coefficient `c_k` of `P_n`. -/
def c (n k : ℕ) : ℤ := (-1) ^ k * n.choose k * (n + k).choose k

/-- The polynomial `P_n`. -/
def P (n : ℕ) (x : ℝ) : ℝ := ∑ k ∈ range (n + 1), (c n k : ℝ) * x ^ k

/-- The integral `I_n`. -/
def I (n : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, -Real.log (x * y) / (1 - x * y) * P n x * P n y

/-- Lebesgue measure on the open unit interval. -/
abbrev μ : Measure ℝ := volume.restrict (Ioo 0 1)

lemma interval (f : ℝ → ℝ) : ∫ x in (0 : ℝ)..1, f x = ∫ x, f x ∂μ := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

lemma ae1 : ∀ᵐ x ∂μ, x ∈ Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo

lemma ae2 : ∀ᵐ p ∂(μ.prod μ), p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo (0 : ℝ) 1 := by
  rw [Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)

lemma ae3 : ∀ᵐ p ∂((μ.prod μ).prod μ),
    (p.1.1 ∈ Ioo (0 : ℝ) 1 ∧ p.1.2 ∈ Ioo (0 : ℝ) 1) ∧ p.2 ∈ Ioo (0 : ℝ) 1 := by
  rw [Measure.prod_restrict, Measure.prod_restrict]
  exact ae_restrict_mem ((measurableSet_Ioo.prod measurableSet_Ioo).prod measurableSet_Ioo)

/-! ### Step 1 -/

lemma pow_int (m : ℕ) : Integrable (fun x : ℝ => x ^ m) μ ∧ ∫ x, x ^ m ∂μ = 1 / ((m : ℝ) + 1) := by
  refine ⟨((continuous_pow m).continuousOn.integrableOn_Icc (a := 0) (b := 1)).mono_set
    Ioo_subset_Icc_self, ?_⟩
  rw [← interval, integral_pow]; simp

lemma log_int (m : ℕ) : Integrable (fun x : ℝ => -Real.log x * x ^ m) μ ∧
    ∫ x, -Real.log x * x ^ m ∂μ = 1 / ((m : ℝ) + 1) ^ 2 := by
  have h : IntervalIntegrable (fun x : ℝ => -Real.log x * x ^ m) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_log'.neg).mul_continuousOn (continuous_pow m).continuousOn
  refine ⟨((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp h), ?_⟩
  rw [← interval]
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  let F : ℝ → ℝ := fun x => x ^ (m + 1) / ((m : ℝ) + 1) ^ 2 - x ^ m * (x * Real.log x) / (m + 1)
  have cont : Continuous F := by
    have := Real.continuous_mul_log
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one (f := F)
    cont.continuousOn ?_ h]
  · simp [F]
  · intro x hx
    have x0 : x ≠ 0 := hx.1.ne'
    have d1 := (hasDerivAt_pow (m + 1) x).div_const (((m : ℝ) + 1) ^ 2)
    have d2 := ((hasDerivAt_pow (m + 1) x).mul (Real.hasDerivAt_log x0)).div_const ((m : ℝ) + 1)
    have e : F = fun x => x ^ (m + 1) / ((m : ℝ) + 1) ^ 2 - x ^ (m + 1) * Real.log x / (m + 1) := by
      funext y; simp only [F]; ring
    rw [e]
    refine (d1.sub d2).congr_deriv ?_
    push_cast
    field_simp
    ring

/-- The kernel `-ln(xy)/(1-xy)`. -/
def ker (p : ℝ × ℝ) : ℝ := -Real.log (p.1 * p.2) / (1 - p.1 * p.2)

/-- The integrand of `J_{rs}`. -/
def mono (r s : ℕ) (p : ℝ × ℝ) : ℝ := ker p * (p.1 ^ r * p.2 ^ s)

/-- The integral `J_{rs}`. -/
def J (r s : ℕ) : ℝ := ∫ p, mono r s p ∂(μ.prod μ)

/-- The member with the number `k` of the series for `J_{rs}`. -/
def term (r s k : ℕ) : ℝ :=
  1 / (((k + r : ℕ) : ℝ) + 1) ^ 2 * (1 / (((k + s : ℕ) : ℝ) + 1)) +
    1 / (((k + r : ℕ) : ℝ) + 1) * (1 / (((k + s : ℕ) : ℝ) + 1) ^ 2)

lemma term_pos (r s k : ℕ) : 0 < term r s k := by unfold term; positivity

lemma term_summable (r s : ℕ) : Summable (term r s) := by
  have h : Summable fun k : ℕ => 2 * (1 / ((k : ℝ) + 1) ^ 2) := by
    have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    exact (by simpa using this : Summable fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2).mul_left 2
  refine .of_nonneg_of_le (fun k => (term_pos r s k).le) (fun k => ?_) h
  have a (t : ℕ) : 1 / (((k + t : ℕ) : ℝ) + 1) ^ 2 ≤ 1 / ((k : ℝ) + 1) ^ 2 := by
    push_cast; gcongr; simp
  have b (t : ℕ) : 1 / (((k + t : ℕ) : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; push_cast
    have : (0 : ℝ) ≤ k := by positivity
    have : (0 : ℝ) ≤ t := by positivity
    linarith
  unfold term
  have := mul_le_mul (a r) (b s) (by positivity) (by positivity)
  have := mul_le_mul (b r) (a s) (by positivity) zero_le_one
  linarith

/-- Step 1, first half: expand the geometric series and integrate term by term. -/
lemma series (r s : ℕ) : HasSum (term r s) (J r s) ∧ Integrable (mono r s) (μ.prod μ) := by
  let f (k : ℕ) (p : ℝ × ℝ) : ℝ := (-Real.log p.1 * p.1 ^ (k + r)) * p.2 ^ (k + s) +
    p.1 ^ (k + r) * (-Real.log p.2 * p.2 ^ (k + s))
  have i1 (k : ℕ) := (log_int (k + r)).1.mul_prod (pow_int (k + s)).1
  have i2 (k : ℕ) := (pow_int (k + r)).1.mul_prod (log_int (k + s)).1
  have fi (k : ℕ) : Integrable (f k) (μ.prod μ) := (i1 k).add (i2 k)
  have fv (k : ℕ) : ∫ p, f k p ∂(μ.prod μ) = term r s k := by
    rw [show f k = fun p => _ from rfl, integral_add (i1 k) (i2 k),
      integral_prod_mul (fun x => -Real.log x * x ^ (k + r)) (fun y => y ^ (k + s)),
      integral_prod_mul (fun x => x ^ (k + r)) (fun y => -Real.log y * y ^ (k + s)),
      (log_int _).2, (log_int _).2, (pow_int _).2, (pow_int _).2, term]
  have fn (k : ℕ) : ∫ p, ‖f k p‖ ∂(μ.prod μ) = term r s k := by
    rw [← fv]
    refine integral_congr_ae ?_
    filter_upwards [ae2] with p ⟨⟨a, b⟩, ⟨c, d⟩⟩
    have := Real.log_neg a b
    have := Real.log_neg c d
    exact Real.norm_of_nonneg (add_nonneg
      (mul_nonneg (mul_nonneg (by linarith) (by positivity)) (by positivity))
      (mul_nonneg (by positivity) (mul_nonneg (by linarith) (by positivity))))
  have key := hasSum_integral_of_summable_integral_norm fi (by simp_rw [fn]; exact term_summable r s)
  have eq : ∫ p, ∑' k, f k p ∂(μ.prod μ) = J r s := by
    refine integral_congr_ae ?_
    filter_upwards [ae2] with p ⟨⟨a, b⟩, ⟨c, d⟩⟩
    have lt : p.1 * p.2 < 1 := by nlinarith
    have g := (hasSum_geometric_of_lt_one (mul_pos a c).le lt).mul_left
      (-Real.log (p.1 * p.2) * (p.1 ^ r * p.2 ^ s))
    refine (HasSum.tsum_eq (?_ : HasSum _
      (-Real.log (p.1 * p.2) * (p.1 ^ r * p.2 ^ s) * (1 - p.1 * p.2)⁻¹))).trans ?_
    · convert g using 2 with k
      simp only [f]
      rw [Real.log_mul a.ne' c.ne', mul_pow]; ring
    · simp only [mono, ker]; ring
  simp_rw [fv] at key
  rw [eq] at key
  refine ⟨key, by_contra fun h => ?_⟩
  have z : J r s = 0 := integral_undef h
  have := key.tsum_eq ▸ key.summable.tsum_pos (fun k => (term_pos r s k).le) 0 (term_pos r s 0)
  linarith

lemma zeta_sum : HasSum (fun m : ℕ => 1 / ((m : ℝ) + 1) ^ 3) zeta3 := by
  have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 3))
  exact (by simpa using this : Summable fun m : ℕ => 1 / ((m : ℝ) + 1) ^ 3).hasSum

/-- Step 1, `J_{rr} = 2(ζ(3) - ∑_{j ≤ r} 1/j³)`. -/
lemma J_diag (r : ℕ) : J r r = 2 * (zeta3 - ∑ j ∈ Finset.Icc 1 r, 1 / (j : ℝ) ^ 3) := by
  have h := (hasSum_nat_add_iff' r).mpr zeta_sum
  have e := (h.mul_left 2)
  refine (series r r).1.unique ?_
  convert e using 2 with k
  · unfold term; push_cast; field_simp; ring
  · rw [Finset.range_eq_Ico, Finset.sum_Ico_eq_sum_range, ← Finset.Ico_succ_right_eq_Icc,
      Finset.sum_Ico_eq_sum_range]
    congr 1
    refine Finset.sum_congr (by simp) fun i _ => ?_
    push_cast; ring

/-- Step 1, `J_{rs} = 1/(r-s) ∑_{s < j ≤ r} 1/j²` for `r > s`; the series telescopes. -/
lemma J_off (r s : ℕ) (h : s < r) :
    J r s = 1 / ((r : ℝ) - s) * ∑ j ∈ Finset.Ioc s r, 1 / (j : ℝ) ^ 2 := by
  have sq : Summable fun m : ℕ => 1 / ((m : ℝ) + 1) ^ 2 := by
    have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    exact (by simpa using this : Summable fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2)
  have hrs : (r : ℝ) - s ≠ 0 := by
    have : (s : ℝ) < r := by exact_mod_cast h
    linarith
  have a := (hasSum_nat_add_iff' s).mpr sq.hasSum
  have b := (hasSum_nat_add_iff' r).mpr sq.hasSum
  have e := (a.sub b).mul_left (1 / ((r : ℝ) - s))
  refine (series r s).1.unique ?_
  convert e using 2 with k
  · unfold term; push_cast
    have : (k : ℝ) + r + 1 ≠ 0 := by positivity
    have : (k : ℝ) + s + 1 ≠ 0 := by positivity
    field_simp; ring
  · rw [sub_sub_sub_cancel_left, ← Finset.sum_range_add_sum_Ico _ h.le, add_sub_cancel_left,
      ← Finset.Ico_succ_succ_eq_Ioc]
    rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr (by simp) fun i _ => ?_
    rw [Order.succ_eq_add_one]; push_cast; ring

lemma J_symm (r s : ℕ) : J r s = J s r := by
  have e : term r s = term s r := by funext k; unfold term; ring
  exact (series r s).1.unique (e ▸ (series s r).1)

/-! ### Step 2 -/

/-- The integer `a_n`. -/
def a (n : ℕ) : ℤ := 2 * ∑ k ∈ range (n + 1), (n.choose k : ℤ) ^ 2 * (n + k).choose k ^ 2

/-- The rational part of `J_{rs}` with the opposite sign. -/
def Jb (r s : ℕ) : ℚ :=
  if r = s then 2 * ∑ j ∈ Finset.Icc 1 r, 1 / (j : ℚ) ^ 3
  else -(1 / ((max r s : ℕ) - (min r s : ℕ) : ℚ)) * ∑ j ∈ Finset.Ioc (min r s) (max r s), 1 / (j : ℚ) ^ 2

/-- The rational number `b_n`. -/
def b (n : ℕ) : ℚ := ∑ r ∈ range (n + 1), ∑ s ∈ range (n + 1), (c n r : ℚ) * c n s * Jb r s

lemma J_eq (r s : ℕ) : J r s = (if r = s then 2 * zeta3 else 0) - (Jb r s : ℝ) := by
  rcases lt_trichotomy r s with h | h | h
  · rw [J_symm, J_off s r h, Jb, ite_eq_right h.ne, ite_eq_right h.ne, max_eq_right h.le, min_eq_left h.le]
    push_cast; ring
  · subst h
    rw [J_diag, Jb, ite_eq_left rfl, ite_eq_left rfl]; push_cast; ring
  · rw [J_off r s h, Jb, ite_eq_right h.ne', ite_eq_right h.ne', max_eq_left h.le, min_eq_right h.le]
    push_cast; ring

lemma expand (n : ℕ) (p : ℝ × ℝ) : ker p * P n p.1 * P n p.2 =
    ∑ r ∈ range (n + 1), ∑ s ∈ range (n + 1), (c n r : ℝ) * c n s * mono r s p := by
  unfold P mono
  rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by ring

lemma integrand_integrable (n : ℕ) :
    Integrable (fun p => ker p * P n p.1 * P n p.2) (μ.prod μ) := by
  simp_rw [expand]
  exact integrable_finsetSum _ fun r _ => integrable_finsetSum _ fun s _ => (series r s).2.const_mul _

lemma I_eq (n : ℕ) : I n = ∫ p, ker p * P n p.1 * P n p.2 ∂(μ.prod μ) := by
  rw [integral_prod _ (integrand_integrable n), I, interval]
  simp_rw [interval]
  rfl

/-- Step 2, `I_n` as a combination of the integrals of monomials. -/
theorem combination (n : ℕ) :
    I n = ∑ r ∈ range (n + 1), ∑ s ∈ range (n + 1), (c n r : ℝ) * c n s * J r s := by
  rw [I_eq]
  simp_rw [expand]
  rw [integral_finsetSum _ fun r _ => integrable_finsetSum _ fun s _ => (series r s).2.const_mul _]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [integral_finsetSum _ fun s _ => (series r s).2.const_mul _]
  exact Finset.sum_congr rfl fun s _ => integral_const_mul _ _

/-- Step 2, the value of `I_n`. -/
theorem value (n : ℕ) : I n = a n * zeta3 - b n := by
  rw [combination]
  simp_rw [J_eq, mul_sub, Finset.sum_sub_distrib]
  congr 1
  · rw [a]; push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r hr => ?_
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, hr, ite_true]
    have : ((-1 : ℝ) ^ r) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    unfold c; push_cast
    linear_combination (2 * (n.choose r : ℝ) ^ 2 * (n + r).choose r ^ 2 * zeta3) * this
  · rw [b]; push_cast; rfl

/-- The least common multiple `d_n` of `1, …, n`. -/
def d (n : ℕ) : ℕ := (Finset.Icc 1 n).lcm id

lemma dvd_d {n j : ℕ} (h : 1 ≤ j) (h' : j ≤ n) : j ∣ d n :=
  Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨h, h'⟩)

lemma unit_d {n j : ℕ} (h : 1 ≤ j) (h' : j ≤ n) : ∃ m : ℤ, (d n : ℚ) * (1 / j) = m := by
  obtain ⟨m, hm⟩ := dvd_d h h'
  refine ⟨m, ?_⟩
  have : (j : ℚ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
  rw [hm]; push_cast; field_simp

lemma sum_int {ι : Type*} (S : Finset ι) (f : ι → ℚ) (h : ∀ i ∈ S, ∃ m : ℤ, f i = m) :
    ∃ m : ℤ, ∑ i ∈ S, f i = m := by
  choose! g hg using h
  exact ⟨∑ i ∈ S, g i, by push_cast; exact Finset.sum_congr rfl hg⟩

/-- Step 2, the denominators. -/
lemma Jb_int (n r s : ℕ) (hr : r ≤ n) (hs : s ≤ n) : ∃ m : ℤ, (d n : ℚ) ^ 3 * Jb r s = m := by
  unfold Jb
  split_ifs with h
  · obtain ⟨m, hm⟩ := sum_int (Finset.Icc 1 r) (fun j => (d n : ℚ) ^ 3 * (1 / (j : ℚ) ^ 3))
      fun j hj => by
        obtain ⟨u, v⟩ := Finset.mem_Icc.mp hj
        obtain ⟨m, hm⟩ := unit_d u (v.trans hr)
        exact ⟨m ^ 3, by push_cast; rw [← hm]; ring⟩
    refine ⟨2 * m, ?_⟩
    push_cast; rw [← hm, ← Finset.mul_sum]; ring
  · have lt : min r s < max r s := by omega
    have le : max r s ≤ n := by omega
    generalize max r s = M at *
    generalize min r s = m₀ at *
    obtain ⟨u, hu⟩ := unit_d (n := n) (j := M - m₀) (by omega) (by omega)
    rw [Nat.cast_sub lt.le] at hu
    obtain ⟨m, hm⟩ := sum_int (Finset.Ioc m₀ M)
      (fun j => (d n : ℚ) ^ 2 * (1 / (j : ℚ) ^ 2)) fun j hj => by
        obtain ⟨u, v⟩ := Finset.mem_Ioc.mp hj
        obtain ⟨m, hm⟩ := unit_d (n := n) (j := j) (by omega) (by omega)
        exact ⟨m ^ 2, by push_cast; rw [← hm]; ring⟩
    refine ⟨-(u * m), ?_⟩
    push_cast; rw [← hm, ← hu, ← Finset.mul_sum]; ring

theorem denominators (n : ℕ) : ∃ m : ℤ, (d n : ℚ) ^ 3 * b n = m := by
  unfold b
  simp_rw [Finset.mul_sum]
  refine sum_int _ _ fun r hr => sum_int _ _ fun s hs => ?_
  obtain ⟨m, hm⟩ := Jb_int n r s (by simp at hr; omega) (by simp at hs; omega)
  exact ⟨c n r * c n s * m, by push_cast; rw [← hm]; ring⟩

/-! ### Integration by parts -/

lemma cdiv {f g : ℝ → ℝ} {s : Set ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x ∈ s, g x ≠ 0) : ContinuousOn (fun x => f x / g x) s :=
  hf.continuousOn.div hg.continuousOn h

/-- The polynomial `x^n (1-x)^n`. -/
def F (n : ℕ) : ℝ[X] := X ^ n * (1 - X) ^ n

/-- `n! P_n` is the `n`-th derivative of `x^n (1-x)^n`. -/
lemma rodrigues (n : ℕ) (x : ℝ) : (n ! : ℝ) * P n x = (derivative^[n] (F n)).eval x := by
  have h := congrArg (fun p => (p.map (Int.castRingHom ℝ)).eval x) (factorial_mul_shiftedLegendre_eq n)
  simp only [Polynomial.map_mul, Polynomial.map_natCast, eval_mul, eval_natCast,
    ← Polynomial.iterate_derivative_map] at h
  rw [show F n = Polynomial.map (Int.castRingHom ℝ) (X ^ n * (1 - X) ^ n) by simp [F],
    Polynomial.map_mul, ← h]
  congr 1
  rw [shiftedLegendre, Polynomial.map_sum, eval_finsetSum, P]
  refine Finset.sum_congr rfl fun k _ => ?_
  have : (n + k).choose n = (n + k).choose k := by rw [Nat.choose_symm_add]
  simp [c, this]

lemma vanish (n m : ℕ) (h : m < n) :
    (derivative^[m] (F n)).eval 0 = 0 ∧ (derivative^[m] (F n)).eval 1 = 0 := by
  have aux (q : ℝ[X]) (t : ℝ) (ht : q.eval t = 0) (dv : q ^ n ∣ F n) :
      (derivative^[m] (F n)).eval t = 0 := by
    obtain ⟨g, hg⟩ := pow_sub_dvd_iterate_derivative_of_pow_dvd m dv
    rw [hg, eval_mul, eval_pow, ht, zero_pow (by omega), zero_mul]
  exact ⟨aux X 0 (by simp) (dvd_mul_right _ _), aux (1 - X) 1 (by simp) (dvd_mul_left _ _)⟩

/-- The `j`-th derivative of `1/(α+βx)`. -/
def g (α β : ℝ) (j : ℕ) (x : ℝ) : ℝ := (-1) ^ j * j ! * β ^ j / (α + β * x) ^ (j + 1)

lemma g_deriv (α β : ℝ) (j : ℕ) (x : ℝ) (h : α + β * x ≠ 0) :
    HasDerivAt (g α β j) (g α β (j + 1) x) x := by
  have d1 : HasDerivAt (fun x => α + β * x) β x := by
    simpa using ((hasDerivAt_id x).const_mul β).const_add α
  have := (d1.fun_pow (j + 1)).fun_inv (pow_ne_zero _ h) |>.const_mul ((-1) ^ j * (j ! : ℝ) * β ^ j)
  refine (this.congr_deriv ?_)
  unfold g
  rw [Nat.factorial_succ]; push_cast
  field_simp
  ring

/-- `n` integrations by parts. -/
lemma parts (n : ℕ) (α β : ℝ) (hα : 0 < α) (hβ : 0 ≤ β) :
    ∫ x in (0 : ℝ)..1, P n x * (1 / (α + β * x)) =
      ∫ x in (0 : ℝ)..1, x ^ n * (1 - x) ^ n * β ^ n / (α + β * x) ^ (n + 1) := by
  have pos (x : ℝ) (hx : x ∈ [[(0 : ℝ), 1]]) : α + β * x ≠ 0 := by
    rw [Set.uIcc_of_le zero_le_one] at hx
    have := mul_nonneg hβ hx.1
    positivity
  have gc (j : ℕ) : ContinuousOn (g α β j) [[(0 : ℝ), 1]] := fun x hx =>
    (g_deriv α β j x (pos x hx)).continuousAt.continuousWithinAt
  have step (j : ℕ) (hj : j ≤ n) :
      ∫ x in (0 : ℝ)..1, (derivative^[n] (F n)).eval x * g α β 0 x =
        (-1) ^ j * ∫ x in (0 : ℝ)..1, (derivative^[n - j] (F n)).eval x * g α β j x := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [ih (by omega)]
      obtain ⟨v0, v1⟩ := vanish n (n - (j + 1)) (by omega)
      have e : n - j = (n - (j + 1)) + 1 := by omega
      have := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt
        (u := fun x => (derivative^[n - (j + 1)] (F n)).eval x) (v := g α β j)
        (u' := fun x => (derivative^[n - j] (F n)).eval x) (v' := g α β (j + 1))
        (a := 0) (b := 1)
        (Polynomial.continuous _).continuousOn (gc j)
        (fun x _ => by rw [e, Function.iterate_succ_apply']; exact Polynomial.hasDerivAt _ x)
        (fun x hx => g_deriv α β j x (pos x (Set.Ioo_subset_Icc_self hx)))
        ((Polynomial.continuous _).intervalIntegrable _ _) ((gc (j + 1)).intervalIntegrable)
      have i (m k : ℕ) : IntervalIntegrable
          (fun x => (derivative^[m] (F n)).eval x * g α β k x) volume 0 1 :=
        ((Polynomial.continuous _).continuousOn.mul (gc k)).intervalIntegrable
      rw [intervalIntegral.integral_add (i _ _) (i _ _), v0, v1] at this
      rw [pow_succ]
      linear_combination (-1) ^ j * this
  have h := step n le_rfl
  have fac : (n ! : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  apply mul_left_cancel₀ fac
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  calc _ = _ := by
        refine intervalIntegral.integral_congr fun x _ => ?_
        simp only [g]
        rw [← mul_assoc, rodrigues]; simp
    _ = _ := h
    _ = _ := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun x _ => ?_
        have : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
        simp only [g, F, Nat.sub_self, Function.iterate_zero, id, eval_mul, eval_pow, eval_X,
          eval_sub, eval_one]
        linear_combination (x ^ n * (1 - x) ^ n * n ! * β ^ n / (α + β * x) ^ (n + 1)) * this

/-- The substitution `z = (1-w)/(1-(1-t)w)` with `t = xy`. -/
lemma substitution (n : ℕ) (t : ℝ) (h0 : 0 < t) (h1 : t < 1) :
    ∫ z in (0 : ℝ)..1, (t * z) ^ n / (1 - (1 - t) * z) ^ (n + 1) =
      ∫ w in (0 : ℝ)..1, (1 - w) ^ n / (1 - (1 - t) * w) := by
  have pos (w : ℝ) (hw : w ∈ [[(1 : ℝ), 0]]) : 0 < 1 - (1 - t) * w := by
    rw [Set.uIcc_of_ge zero_le_one] at hw
    nlinarith [hw.1, hw.2]
  let ψ : ℝ → ℝ := fun w => (1 - w) / (1 - (1 - t) * w)
  let ψ' : ℝ → ℝ := fun w => -t / (1 - (1 - t) * w) ^ 2
  have den (w : ℝ) (hw : w ∈ [[(1 : ℝ), 0]]) : 1 - (1 - t) * ψ w = t / (1 - (1 - t) * w) := by
    have := (pos w hw).ne'
    simp only [ψ]; field_simp; ring
  have cψ : ContinuousOn ψ' [[(1 : ℝ), 0]] :=
    cdiv (f := fun _ => -t) (g := fun w => (1 - (1 - t) * w) ^ 2) (by fun_prop) (by fun_prop)
      fun w hw => pow_ne_zero _ (pos w hw).ne'
  let G : ℝ → ℝ := fun z => (t * z) ^ n / (1 - (1 - t) * z) ^ (n + 1)
  have cG : ContinuousOn G (ψ '' [[(1 : ℝ), 0]]) := by
    refine cdiv (f := fun z => (t * z) ^ n) (g := fun z => (1 - (1 - t) * z) ^ (n + 1))
      (by fun_prop) (by fun_prop) ?_
    rintro _ ⟨w, hw, rfl⟩
    rw [den w hw]
    exact pow_ne_zero _ (div_pos h0 (pos w hw)).ne'
  have dψ (w : ℝ) (hw : w ∈ [[(1 : ℝ), 0]]) : HasDerivAt ψ (ψ' w) w := by
    have d1 : HasDerivAt (fun w : ℝ => 1 - w) (-1) w := by
      simpa using (hasDerivAt_id w).const_sub 1
    have d2 : HasDerivAt (fun w : ℝ => 1 - (1 - t) * w) (-(1 - t)) w := by
      simpa using ((hasDerivAt_id w).const_mul (1 - t)).const_sub 1
    refine (d1.fun_div d2 (pos w hw).ne').congr_deriv ?_
    simp only [ψ']; congr 1; ring
  have key := intervalIntegral.integral_comp_mul_deriv' dψ cψ cG
  rw [show ψ 1 = 0 by simp [ψ], show ψ 0 = 1 by simp [ψ] ] at key
  change ∫ z in (0 : ℝ)..1, G z = _
  rw [← key, intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun w hw => ?_
  rw [Set.uIcc_comm] at hw
  have := (pos w hw).ne'
  simp only [Function.comp, G, den w hw, ψ']
  simp only [ψ]
  generalize 1 - (1 - t) * w = q at *
  simp only [div_pow, mul_pow]
  field_simp
  ring

/-! ### Step 3 -/

lemma Q_pos {t z : ℝ} (h0 : 0 < t) (hz : z ∈ Set.Icc (0 : ℝ) 1) : 0 < 1 - (1 - t) * z := by
  rcases hz.2.eq_or_lt with h | h
  · rw [h]; linarith
  · nlinarith [hz.1, mul_nonneg h0.le hz.1]

/-- Step 3. -/
lemma third {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    ∫ z in (0 : ℝ)..1, 1 / (1 - (1 - t) * z) = -Real.log t / (1 - t) := by
  have ne : 1 - t ≠ 0 := by linarith
  have pos (z : ℝ) (hz : z ∈ [[(0 : ℝ), 1]]) : 1 - (1 - t) * z ≠ 0 := by
    rw [Set.uIcc_of_le zero_le_one] at hz; exact (Q_pos h0 hz).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun z => -Real.log (1 - (1 - t) * z) / (1 - t))]
  · simp
  · intro z hz
    have d2 : HasDerivAt (fun w : ℝ => 1 - (1 - t) * w) (-(1 - t)) z := by
      simpa using ((hasDerivAt_id z).const_mul (1 - t)).const_sub 1
    refine ((d2.log (pos z hz)).fun_neg.div_const _).congr_deriv ?_
    have := pos z hz
    field_simp
  · exact ContinuousOn.intervalIntegrable
      (cdiv (f := fun _ => 1) (g := fun z => 1 - (1 - t) * z) (by fun_prop) (by fun_prop) pos)

/-! ### Fubini on the cube -/

instance : IsProbabilityMeasure μ := ⟨by simp [μ]⟩

/-- The product measure on the open cube; the points are `((x, y), z)`. -/
abbrev ν : Measure ((ℝ × ℝ) × ℝ) := (μ.prod μ).prod μ

lemma over_z {G : (ℝ × ℝ) × ℝ → ℝ} (h : Integrable G ν) :
    ∫ p, G p ∂ν = ∫ q, (∫ z in (0 : ℝ)..1, G (q, z)) ∂(μ.prod μ) := by
  rw [integral_prod _ h]; simp_rw [interval]

lemma over_x {G : (ℝ × ℝ) × ℝ → ℝ} (h : Integrable G ν) :
    ∫ p, G p ∂ν = ∫ q, (∫ x in (0 : ℝ)..1, G ((x, q.1), q.2)) ∂(μ.prod μ) := by
  have mp := (measurePreserving_prodAssoc μ μ μ).symm
  rw [← mp.integral_comp' (g := G), integral_prod_symm (f := fun x => G (MeasurableEquiv.prodAssoc.symm x)) (mp.integrable_comp_of_integrable h)]
  simp_rw [interval]; rfl

lemma over_y {G : (ℝ × ℝ) × ℝ → ℝ} (h : Integrable G ν) :
    ∫ p, G p ∂ν = ∫ q, (∫ y in (0 : ℝ)..1, G ((q.1, y), q.2)) ∂(μ.prod μ) := by
  let e : ((ℝ × ℝ) × ℝ) ≃ᵐ ((ℝ × ℝ) × ℝ) := MeasurableEquiv.prodComm.prodCongr (.refl ℝ)
  have mp : MeasurePreserving e ν ν := Measure.measurePreserving_swap.prod (.id μ)
  rw [← mp.integral_comp' (g := G), over_x (G := fun x => G (e x)) (mp.integrable_comp_of_integrable h)]
  rfl

/-- The denominator `1-(1-xy)z`. -/
def Q (p : (ℝ × ℝ) × ℝ) : ℝ := 1 - (1 - p.1.1 * p.1.2) * p.2

lemma Q_meas : Measurable Q := by unfold Q; fun_prop

lemma P_cont (n : ℕ) : Continuous (P n) := by unfold P; fun_prop

lemma aeQ : ∀ᵐ p ∂ν, 0 < Q p ∧
    (p.1.1 ∈ Ioo (0 : ℝ) 1 ∧ p.1.2 ∈ Ioo (0 : ℝ) 1) ∧ p.2 ∈ Ioo (0 : ℝ) 1 := by
  filter_upwards [ae3] with p hp
  exact ⟨Q_pos (mul_pos hp.1.1.1 hp.1.2.1) (Ioo_subset_Icc_self hp.2), hp⟩

/-- The integral of `1/(1-(1-xy)z)` over the cube is `J_{00} = 2ζ(3)`, and it is finite. -/
lemma kernel : Integrable (fun p => 1 / Q p) ν ∧ ∫ p, 1 / Q p ∂ν = 2 * zeta3 := by
  have inner : ∀ᵐ q ∂(μ.prod μ), ∫ z in (0 : ℝ)..1, 1 / Q (q, z) = mono 0 0 q := by
    filter_upwards [ae2] with q hq
    have lt : q.1 * q.2 < 1 := by nlinarith [hq.1.1, hq.1.2, hq.2.1, hq.2.2]
    rw [mono, ker, pow_zero, pow_zero, mul_one, mul_one, ← third (mul_pos hq.1.1 hq.2.1) lt]
    rfl
  have int : Integrable (fun p => 1 / Q p) ν := by
    rw [integrable_prod_iff (by exact (Q_meas.const_div 1).aestronglyMeasurable)]
    refine ⟨?_, (series 0 0).2.congr ?_⟩
    · filter_upwards [ae2] with q hq
      refine (ContinuousOn.integrableOn_Icc (a := (0 : ℝ)) (b := 1) (cdiv
        (f := fun _ => 1) (g := fun z => Q (q, z)) (by fun_prop) (by unfold Q; fun_prop) fun z hz =>
          (Q_pos (mul_pos hq.1.1 hq.2.1) hz).ne')).mono_set Ioo_subset_Icc_self
    · filter_upwards [inner, ae2] with q h hq
      rw [← h, interval]
      refine integral_congr_ae ?_
      filter_upwards [ae1] with z hz
      exact (Real.norm_of_nonneg (one_div_nonneg.mpr
        (Q_pos (mul_pos hq.1.1 hq.2.1) (Ioo_subset_Icc_self hz)).le)).symm
  refine ⟨int, ?_⟩
  rw [over_z int, integral_congr_ae inner]
  have := J_diag 0
  rw [J] at this
  simpa using this

/-- Measurable functions that are at most `C/(1-(1-xy)z)` are integrable. -/
lemma dominated (G : (ℝ × ℝ) × ℝ → ℝ) (hG : Measurable G) (C : ℝ)
    (h : ∀ᵐ p ∂ν, |G p| ≤ C * (1 / Q p)) : Integrable G ν :=
  (kernel.1.const_mul C).mono' hG.aestronglyMeasurable h

lemma P_bound (n : ℕ) : ∃ C, ∀ x ∈ Ioo (0 : ℝ) 1, |P n x| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ) 1)
    (P_cont n).continuousOn
  exact ⟨C, fun x hx => hC x (Ioo_subset_Icc_self hx)⟩

/-! ### Steps 4 and 5 -/

/-- The integrand after step 3. -/
def G1 (n : ℕ) (p : (ℝ × ℝ) × ℝ) : ℝ := P n p.1.2 * (P n p.1.1 * (1 / Q p))
/-- The nonnegative part of the integrand after the first integrations by parts. -/
def H (n : ℕ) (p : (ℝ × ℝ) × ℝ) : ℝ :=
  p.1.1 ^ n * (1 - p.1.1) ^ n * (p.1.2 * p.2) ^ n / Q p ^ (n + 1)
/-- The integrand after the first integrations by parts. -/
def G2 (n : ℕ) (p : (ℝ × ℝ) × ℝ) : ℝ := P n p.1.2 * H n p
/-- The integrand of step 4. -/
def G3 (n : ℕ) (p : (ℝ × ℝ) × ℝ) : ℝ := (1 - p.1.1) ^ n * (1 - p.2) ^ n * P n p.1.2 / Q p
/-- The integrand of step 5. -/
def G4 (n : ℕ) (p : (ℝ × ℝ) × ℝ) : ℝ := p.1.1 ^ n * (1 - p.1.1) ^ n * (p.1.2 ^ n * (1 - p.1.2) ^ n) *
  (p.2 ^ n * (1 - p.2) ^ n) / Q p ^ (n + 1)

lemma int1 (n : ℕ) : Integrable (G1 n) ν := by
  obtain ⟨C, hC⟩ := P_bound n
  have m := Q_meas
  have c := (P_cont n).measurable
  refine dominated _ (by unfold G1; fun_prop) (C * C) ?_
  filter_upwards [aeQ] with p ⟨q, ⟨hx, hy⟩, hz⟩
  have q' : 0 < 1 / Q p := one_div_pos.mpr q
  rw [G1, abs_mul, abs_mul, abs_of_pos q', ← mul_assoc]
  have := (abs_nonneg _).trans (hC _ hx)
  gcongr
  exacts [hC _ hy, hC _ hx]

lemma bound3 (n : ℕ) : ∀ᵐ p ∂ν, |(1 - p.1.1) ^ n * (1 - p.2) ^ n| ≤ 1 := by
  filter_upwards [aeQ] with p ⟨q, ⟨hx, hy⟩, hz⟩
  have a1 : 0 ≤ 1 - p.1.1 := by linarith [hx.2]
  have a2 : 0 ≤ 1 - p.2 := by linarith [hz.2]
  rw [abs_of_nonneg (by positivity)]
  exact (mul_le_mul (pow_le_one₀ a1 (by linarith [hx.1])) (pow_le_one₀ a2 (by linarith [hz.1]))
    (by positivity) zero_le_one).trans (one_mul _).le

lemma int3 (n : ℕ) : Integrable (G3 n) ν := by
  obtain ⟨C, hC⟩ := P_bound n
  have m := Q_meas
  have c := (P_cont n).measurable
  refine dominated _ (by unfold G3; fun_prop) (1 * C) ?_
  filter_upwards [aeQ, bound3 n] with p ⟨q, ⟨hx, hy⟩, hz⟩ h
  have q' : 0 < 1 / Q p := one_div_pos.mpr q
  rw [G3, div_eq_mul_one_div, abs_mul, abs_mul, abs_of_pos q']
  gcongr
  exact hC _ hy

/-- The substitution under the integral sign. -/
lemma inner_z (n : ℕ) : ∀ᵐ q ∂(μ.prod μ), ∫ z in (0 : ℝ)..1, H n (q, z) =
    ∫ w in (0 : ℝ)..1, (1 - q.1) ^ n * (1 - w) ^ n * (1 / Q (q, w)) := by
  filter_upwards [ae2] with q hq
  have lt : q.1 * q.2 < 1 := by nlinarith [hq.1.1, hq.1.2, hq.2.1, hq.2.2]
  have := congrArg ((1 - q.1) ^ n * ·) (substitution n _ (mul_pos hq.1.1 hq.2.1) lt)
  simp only [← intervalIntegral.integral_const_mul] at this
  convert this using 3 with z w
  · unfold H Q; ring
  · unfold Q; ring

/-- The integrand in the middle has a finite integral, computed by the substitution. -/
lemma intH (n : ℕ) : Integrable (H n) ν := by
  have m := Q_meas
  have mH : Measurable (H n) := by unfold H; fun_prop
  have dom : Integrable (fun p : (ℝ × ℝ) × ℝ => (1 - p.1.1) ^ n * (1 - p.2) ^ n * (1 / Q p)) ν := by
    refine dominated _ (by fun_prop) 1 ?_
    filter_upwards [aeQ, bound3 n] with p ⟨q, _⟩ h
    have q' : 0 < 1 / Q p := one_div_pos.mpr q
    rw [abs_mul, abs_of_pos q']
    gcongr
  rw [integrable_prod_iff mH.aestronglyMeasurable]
  refine ⟨?_, dom.integral_prod_left.congr ?_⟩
  · filter_upwards [ae2] with q hq
    refine (ContinuousOn.integrableOn_Icc (a := (0 : ℝ)) (b := 1) (cdiv
      (f := fun z => q.1 ^ n * (1 - q.1) ^ n * (q.2 * z) ^ n) (g := fun z => Q (q, z) ^ (n + 1))
      (by fun_prop) (by unfold Q; fun_prop)
      fun z hz => pow_ne_zero _ (Q_pos (mul_pos hq.1.1 hq.2.1) hz).ne')).mono_set Ioo_subset_Icc_self
  · filter_upwards [inner_z n, ae2] with q h hq
    rw [interval, interval] at h
    rw [← h]
    refine integral_congr_ae ?_
    filter_upwards [ae1] with z hz
    have : 0 < Q (q, z) := Q_pos (mul_pos hq.1.1 hq.2.1) (Ioo_subset_Icc_self hz)
    have a1 : 0 ≤ 1 - q.1 := by linarith [hq.1.2]
    have := hq.1.1
    have := hq.2.1
    have := hz.1
    refine (Real.norm_of_nonneg ?_).symm
    unfold H; positivity

lemma int2 (n : ℕ) : Integrable (G2 n) ν := by
  obtain ⟨C, hC⟩ := P_bound n
  have m := Q_meas
  have c := (P_cont n).measurable
  refine ((intH n).norm.const_mul C).mono' (by unfold G2 H; fun_prop) ?_
  filter_upwards [aeQ] with p ⟨q, ⟨hx, hy⟩, hz⟩
  rw [G2, norm_mul]
  gcongr
  exact hC _ hy

/-- Step 4, with the integrand before and after the substitution. -/
theorem fourth (n : ℕ) : I n = ∫ p, G3 n p ∂ν := by
  have one : I n = ∫ p, G1 n p ∂ν := by
    rw [I_eq, over_z (int1 n)]
    refine integral_congr_ae ?_
    filter_upwards [ae2] with q hq
    have lt : q.1 * q.2 < 1 := by nlinarith [hq.1.1, hq.1.2, hq.2.1, hq.2.2]
    simp only [G1, intervalIntegral.integral_const_mul]
    have := third (mul_pos hq.1.1 hq.2.1) lt
    rw [show (∫ z in (0 : ℝ)..1, 1 / Q (q, z)) = _ from this, ker]
    ring
  have two : ∫ p, G1 n p ∂ν = ∫ p, G2 n p ∂ν := by
    rw [over_x (int1 n), over_x (int2 n)]
    refine integral_congr_ae ?_
    filter_upwards [ae2] with q hq
    simp only [G1, G2, intervalIntegral.integral_const_mul]
    congr 1
    have e (x : ℝ) : Q ((x, q.1), q.2) = (1 - q.2) + (q.1 * q.2) * x := by unfold Q; ring
    simp only [H, e]
    exact parts n _ _ (by linarith [hq.2.2]) (mul_nonneg hq.1.1.le hq.2.1.le)
  rw [one, two, over_z (int2 n), over_z (int3 n)]
  refine integral_congr_ae ?_
  filter_upwards [inner_z n] with q h
  simp only [G2, intervalIntegral.integral_const_mul]
  rw [h, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun w _ => ?_
  simp only [G3]; ring

/-- Step 6, the bound for the small factor. -/
lemma small (x y w : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) (hw : w ∈ Ioo (0 : ℝ) 1) :
    x * (1 - x) * (y * (1 - y)) * (w * (1 - w)) / (1 - (1 - x * y) * w) ≤ 1 / 27 := by
  have root (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) : √u * (1 - u) ≤ 2 / (3 * √3) := by
    have s3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
    have su : √u * √u = u := Real.mul_self_sqrt hu.1.le
    have p3 : 0 < √3 := by positivity
    have pu : 0 < √u := Real.sqrt_pos.mpr hu.1
    rw [le_div_iff₀ (by positivity)]
    -- with `s = √3 √u` this is `(s-1)²(s+2) ≥ 0`
    have := mul_nonneg (sq_nonneg (√3 * √u - 1)) (by positivity : 0 ≤ √3 * √u + 2)
    have e : (√3 * √u - 1) ^ 2 * (√3 * √u + 2) = √3 * √u * ((√3 * √3) * (√u * √u)) - 3 * (√3 * √u) + 2 := by
      ring
    rw [e, s3, su] at this
    nlinarith
  have half : √(w * (1 - w)) ≤ 1 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; nlinarith [sq_nonneg (2 * w - 1)]
  have w1 : 0 < 1 - w := by linarith [hw.2]
  have x1 : 0 < 1 - x := by linarith [hx.2]
  have y1 : 0 < 1 - y := by linarith [hy.2]
  have x0 := hx.1
  have y0 := hy.1
  have w0 := hw.1
  -- the arithmetic and the geometric mean
  have mean : 2 * (√x * √y * √(w * (1 - w))) ≤ 1 - (1 - x * y) * w := by
    have e : √x * √y * √(w * (1 - w)) = √(1 - w) * √(x * y * w) := by
      rw [← Real.sqrt_mul x0.le, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul w1.le]
      congr 1; ring
    rw [e]
    have a1 := Real.mul_self_sqrt w1.le
    have a2 := Real.mul_self_sqrt (by positivity : 0 ≤ x * y * w)
    nlinarith [sq_nonneg (√(1 - w) - √(x * y * w))]
  have sx := Real.mul_self_sqrt x0.le
  have sy := Real.mul_self_sqrt y0.le
  have sw := Real.mul_self_sqrt (by positivity : 0 ≤ w * (1 - w))
  have s3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  calc _ ≤ x * (1 - x) * (y * (1 - y)) * (w * (1 - w)) / (2 * (√x * √y * √(w * (1 - w)))) := by
        gcongr
    _ = 1 / 2 * (√x * (1 - x)) * (√y * (1 - y)) * √(w * (1 - w)) := by
        rw [div_eq_iff (by positivity)]
        calc _ = (√x * √x) * (1 - x) * ((√y * √y) * (1 - y)) * (√(w * (1 - w)) * √(w * (1 - w))) := by
              rw [sx, sy, sw]
          _ = _ := by ring
    _ ≤ 1 / 2 * (2 / (3 * √3)) * (2 / (3 * √3)) * (1 / 2) := by
        gcongr
        exacts [root x hx, root y hy]
    _ = 1 / (9 * (√3 * √3)) := by field_simp; ring
    _ = 1 / 27 := by rw [s3]; norm_num

lemma bound4 (n : ℕ) : ∀ᵐ p ∂ν, 0 < G4 n p ∧ G4 n p ≤ (1 / 27) ^ n * (1 / Q p) := by
  filter_upwards [aeQ] with p ⟨q, ⟨hx, hy⟩, hz⟩
  have a1 : 0 < 1 - p.1.1 := by linarith [hx.2]
  have a2 : 0 < 1 - p.1.2 := by linarith [hy.2]
  have a3 : 0 < 1 - p.2 := by linarith [hz.2]
  have := hx.1
  have := hy.1
  have := hz.1
  refine ⟨by unfold G4; positivity, ?_⟩
  have e : G4 n p = (p.1.1 * (1 - p.1.1) * (p.1.2 * (1 - p.1.2)) * (p.2 * (1 - p.2)) / Q p) ^ n *
      (1 / Q p) := by
    unfold G4; rw [div_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow]; field_simp; ring
  rw [e]
  have nn : 0 ≤ p.1.1 * (1 - p.1.1) * (p.1.2 * (1 - p.1.2)) * (p.2 * (1 - p.2)) / Q p := by positivity
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ nn (small _ _ _ hx hy hz) n) (by positivity)

lemma int4 (n : ℕ) : Integrable (G4 n) ν := by
  have m := Q_meas
  refine dominated _ (by unfold G4; fun_prop) ((1 / 27) ^ n) ?_
  filter_upwards [bound4 n] with p h
  rw [abs_of_pos h.1]; exact h.2

/-- Step 5. -/
theorem fifth (n : ℕ) : I n = ∫ p, G4 n p ∂ν := by
  rw [fourth, over_y (int3 n), over_y (int4 n)]
  refine integral_congr_ae ?_
  filter_upwards [ae2] with q hq
  have h := congrArg ((1 - q.1) ^ n * (1 - q.2) ^ n * ·)
    (parts n (1 - q.2) (q.1 * q.2) (by linarith [hq.2.2]) (mul_nonneg hq.1.1.le hq.2.1.le))
  simp only [← intervalIntegral.integral_const_mul] at h
  have e (y : ℝ) : Q ((q.1, y), q.2) = (1 - q.2) + (q.1 * q.2) * y := by unfold Q; ring
  convert h using 3 with y y
  · simp only [G3, e]; ring
  · simp only [G4, e]; ring

/-- Step 6. -/
theorem size (n : ℕ) : 0 < I n ∧ I n ≤ 2 * zeta3 / 27 ^ n := by
  rw [fifth]
  have nn : 0 ≤ᵐ[ν] G4 n := by filter_upwards [bound4 n] with p h using h.1.le
  constructor
  · refine lt_of_le_of_ne (integral_nonneg_of_ae nn) fun h => ?_
    have z := (integral_eq_zero_iff_of_nonneg_ae nn (int4 n)).mp h.symm
    obtain ⟨p, h1, h2⟩ := (z.and (bound4 n)).exists
    exact h2.1.ne' h1
  · calc _ ≤ ∫ p, (1 / 27) ^ n * (1 / Q p) ∂ν := by
          refine integral_mono_ae (int4 n) (kernel.1.const_mul _) ?_
          filter_upwards [bound4 n] with p h using h.2
      _ = _ := by rw [integral_const_mul, kernel.2]; rw [one_div_pow]; ring

/-- `P_n` is `1/n!` times the `n`-th derivative of `x^n (1-x)^n`. -/
lemma P_deriv (n : ℕ) (x : ℝ) :
    P n x = 1 / (n ! : ℝ) * iteratedDeriv n (fun x : ℝ => x ^ n * (1 - x) ^ n) x := by
  have h (k : ℕ) (f : ℝ[X]) :
      iteratedDeriv k (fun x => f.eval x) = fun x => (derivative^[k] f).eval x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
      funext x; exact (Polynomial.hasDerivAt _ x).deriv
  have e : (fun x : ℝ => x ^ n * (1 - x) ^ n) = fun x => (F n).eval x := by simp [F]
  rw [e, h]
  change _ = 1 / (n ! : ℝ) * (derivative^[n] (F n)).eval x
  rw [← rodrigues]
  field_simp

/-- nt.approx.zeta-three-integrals.proof. The two descriptions of `P_n`, part (a) and part (b),
for the iterated integral `I n`. -/
theorem integrals (n : ℕ) :
    (∀ x : ℝ, 1 / (n ! : ℝ) * iteratedDeriv n (fun x : ℝ => x ^ n * (1 - x) ^ n) x =
      ∑ k ∈ range (n + 1), (-1) ^ k * (n.choose k : ℝ) * (n + k).choose k * x ^ k) ∧
    (∃ b : ℚ, ∃ m : ℤ,
      I n = ((2 * ∑ k ∈ range (n + 1), n.choose k ^ 2 * (n + k).choose k ^ 2 : ℕ) : ℝ) * zeta3 - b ∧
      (((Finset.Icc 1 n).lcm id : ℕ) : ℚ) ^ 3 * b = m) ∧
    0 < I n ∧ I n ≤ 2 * zeta3 / 27 ^ n := by
  refine ⟨fun x => ?_, ⟨b n, ?_⟩, size n⟩
  · rw [← P_deriv, P]; simp [c]
  · obtain ⟨m, hm⟩ := denominators n
    refine ⟨m, ?_, hm⟩
    rw [value, a]; push_cast; rfl

end
end Arche.Lessons.Approximation.ZetaThreeIntegrals

