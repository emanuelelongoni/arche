import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

open Set Filter Topology MeasureTheory

namespace Arche.Developments.UnderTheBell.Claim9

/-!
Certificate for the claim `m9` of `dev.ana.integral.gaussian.under-the-bell`: the two parts of the
problem "On the edge", by the arguments of the solution. The exponent `p` is a real number.
-/

/-! ### The sums with logarithms -/

/-- The function `1 / (x (log x)^p)`. -/
noncomputable def F (p x : ℝ) : ℝ := 1 / (x * Real.log x ^ p)

theorem log_pos' {x : ℝ} (hx : x ∈ Ici (2 : ℝ)) : 0 < Real.log x :=
  Real.log_pos (lt_of_lt_of_le one_lt_two hx)

theorem F_pos (p : ℝ) {x : ℝ} (hx : x ∈ Ici (2 : ℝ)) : 0 < F p x := by
  have := log_pos' hx
  have : 0 < x := lt_of_lt_of_le two_pos hx
  unfold F
  positivity

theorem F_anti {p : ℝ} (hp : 0 < p) : AntitoneOn (F p) (Ici 2) := by
  intro x hx y hy h
  have x0 : 0 < x := lt_of_lt_of_le two_pos hx
  have lx := log_pos' hx
  unfold F
  have : Real.log x ^ p ≤ Real.log y ^ p :=
    Real.rpow_le_rpow lx.le (Real.log_le_log x0 h) hp.le
  have y0 : 0 < y := x0.trans_le h
  gcongr

theorem F_int {p : ℝ} (hp : 0 < p) {b : ℝ} (hb : 2 ≤ b) : IntervalIntegrable (F p) volume 2 b := by
  refine ((F_anti hp).mono ?_).intervalIntegrable
  rw [uIcc_of_le hb]
  exact fun x hx => hx.1

/-- The area for `p ≠ 1`. -/
theorem area_ne {p : ℝ} (hp : 0 < p) (h1 : p ≠ 1) {b : ℝ} (hb : 2 ≤ b) :
    ∫ x in (2 : ℝ)..b, F p x = (Real.log b ^ (1 - p) - Real.log 2 ^ (1 - p)) / (1 - p) := by
  have h0 : 1 - p ≠ 0 := sub_ne_zero.2 h1.symm
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => Real.log x ^ (1 - p) / (1 - p)) (fun x hx => ?_) (F_int hp hb)]
  · ring
  · rw [uIcc_of_le hb] at hx
    have lx := log_pos' hx.1
    have x0 : 0 < x := lt_of_lt_of_le two_pos hx.1
    convert ((Real.hasDerivAt_log x0.ne').rpow_const (p := 1 - p) (Or.inl lx.ne')).div_const
      (1 - p) using 1
    rw [F, show 1 - p - 1 = -p by ring, Real.rpow_neg lx.le]
    field_simp

/-- The area for `p = 1`. -/
theorem area_one {b : ℝ} (hb : 2 ≤ b) :
    ∫ x in (2 : ℝ)..b, F 1 x = Real.log (Real.log b) - Real.log (Real.log 2) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => Real.log (Real.log x)) (fun x hx => ?_) (F_int one_pos hb)]
  rw [uIcc_of_le hb] at hx
  have lx := log_pos' hx.1
  have x0 : 0 < x := lt_of_lt_of_le two_pos hx.1
  convert (Real.hasDerivAt_log x0.ne').log lx.ne' using 1
  rw [F, Real.rpow_one]
  field_simp

theorem area_lt {p : ℝ} (hp : 1 < p) {b : ℝ} (hb : 2 ≤ b) :
    ∫ x in (2 : ℝ)..b, F p x < Real.log 2 ^ (1 - p) / (p - 1) := by
  rw [area_ne (by linarith) hp.ne' hb, ← neg_div_neg_eq, neg_sub, neg_sub]
  have := Real.rpow_pos_of_pos (log_pos' hb) (1 - p)
  exact div_lt_div_of_pos_right (by linarith) (by linarith)

theorem mem2 (n : ℕ) : (2 : ℝ) + n ∈ Ici (2 : ℝ) := by simp

/-- `p > 1`: the areas stay below a bound, and so do the sums. -/
theorem conv {p : ℝ} (hp : 1 < p) : Summable fun n : ℕ => F p (2 + n) := by
  refine summable_of_sum_range_le (c := F p 2 + Real.log 2 ^ (1 - p) / (p - 1))
    (fun n => (F_pos p (mem2 n)).le) fun n => ?_
  have h := ((F_anti (by linarith : 0 < p)).mono (fun x hx => hx.1) :
    AntitoneOn (F p) (Icc 2 (2 + n))).sum_le_integral
  have a := area_lt hp (mem2 n)
  have s : ∑ i ∈ Finset.range (n + 1), F p (2 + i) =
      ∑ i ∈ Finset.range n, F p (2 + (i + 1 : ℕ)) + F p 2 := by
    rw [Finset.sum_range_succ']
    simp
  have m : ∑ i ∈ Finset.range n, F p (2 + i) ≤ ∑ i ∈ Finset.range (n + 1), F p (2 + i) := by
    rw [Finset.sum_range_succ]
    linarith [F_pos p (mem2 n)]
  linarith

theorem loglog : Tendsto (fun n : ℕ => Real.log (Real.log (2 + n))) atTop atTop :=
  Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
    (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop))

/-- `p = 1`: the areas `log (log n) - log (log 2)` pass every bound. -/
theorem div_one : ¬ Summable fun n : ℕ => F 1 (2 + n) := by
  intro s
  obtain ⟨n, hn⟩ := (loglog.eventually_gt_atTop
    (∑' n : ℕ, F 1 (2 + n) + Real.log (Real.log 2))).exists
  have h := ((F_anti one_pos).mono (fun x hx => hx.1) :
    AntitoneOn (F 1) (Icc 2 (2 + n))).integral_le_sum
  rw [area_one (mem2 n)] at h
  have := s.sum_le_tsum (Finset.range n) fun i _ => (F_pos 1 (mem2 i)).le
  linarith

/-- `p < 1`: from `n = 3` on the terms are at least those for `p = 1`. -/
theorem compare {p : ℝ} (hp : p < 1) {n : ℕ} (hn : 3 ≤ n) : F 1 n < F p n := by
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have l : 1 < Real.log n := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have : Real.log n ^ p < Real.log n ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt l hp
  have h0 : 0 < Real.log n ^ p := Real.rpow_pos_of_pos (by linarith) p
  unfold F
  gcongr

theorem div_lt {p : ℝ} (hp : p < 1) : ¬ Summable fun n : ℕ => F p (2 + n) := by
  intro s
  refine div_one ?_
  rw [← summable_nat_add_iff 1] at s ⊢
  refine s.of_nonneg_of_le (fun n => (F_pos 1 (mem2 _)).le) fun n => ?_
  have := compare hp (n := 2 + (n + 1)) (by omega)
  push_cast at this ⊢
  exact this.le

/-! ### The narrow peaks -/

/-- The peak of the height `1` at `n + 1`: a triangle whose base has the width `2^(-(n + 1))`. -/
noncomputable def peak (n : ℕ) (x : ℝ) : ℝ := max 0 (1 - 2 ^ (n + 2) * |x - (n + 1)|)

/-- The function that is `0` but for a peak at each of `1, 2, 3, …`. -/
noncomputable def f (x : ℝ) : ℝ := ∑' n : ℕ, peak n x

theorem peak_cont (n : ℕ) : Continuous (peak n) := by unfold peak; fun_prop

theorem peak_nonneg (n : ℕ) (x : ℝ) : 0 ≤ peak n x := le_max_left _ _

/-- The peak is `0` outside its base. -/
theorem peak_zero {n : ℕ} {x : ℝ} (h : 1 / 2 ^ (n + 2) ≤ |x - (n + 1)|) : peak n x = 0 := by
  rw [div_le_iff₀ (by positivity)] at h
  exact max_eq_left (by linarith)

theorem peak_far {n : ℕ} {x : ℝ} (h : 1 / 4 ≤ |x - (n + 1)|) : peak n x = 0 := by
  refine peak_zero (le_trans ?_ h)
  refine one_div_le_one_div_of_le (by norm_num) ?_
  rw [pow_add]
  nlinarith [one_le_pow₀ (one_le_two : (1 : ℝ) ≤ 2) (n := n)]

/-- Up to `N` only the first `N` peaks count. -/
theorem f_eq (N : ℕ) {x : ℝ} (hx : x ≤ N) : f x = ∑ n ∈ Finset.range N, peak n x := by
  refine tsum_eq_sum fun n hn => peak_far ?_
  rw [Finset.mem_range, not_lt] at hn
  have : (N : ℝ) ≤ n := by exact_mod_cast hn
  rw [abs_of_nonpos (by linarith)]
  linarith

theorem f_cont : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨N, hN⟩ := exists_nat_gt x
  have c : Continuous fun x => ∑ n ∈ Finset.range N, peak n x :=
    continuous_finsetSum _ fun n _ => peak_cont n
  refine c.continuousAt.congr ?_
  filter_upwards [Iio_mem_nhds hN] with y hy
  exact (f_eq N (le_of_lt hy)).symm

theorem f_nat (n : ℕ) : f (n + 1) = 1 := by
  rw [f, tsum_eq_single n]
  · simp [peak]
  · intro m hm
    refine peak_far ?_
    have h : (1 : ℝ) ≤ |((n : ℤ) - (m : ℤ) : ℤ)| := by
      have k : (n : ℤ) - m ≠ 0 := by omega
      exact_mod_cast Int.one_le_abs k
    push_cast at h
    rw [show (n : ℝ) + 1 - (m + 1) = n - m by ring]
    linarith

/-- The area of a peak. -/
theorem peak_area (n : ℕ) : ∫ x : ℝ, peak n x = 1 / 2 * (1 / 2 ^ (n + 1)) ∧
    Integrable (peak n) := by
  set h : ℝ := 1 / 2 ^ (n + 2) with hh
  have h0 : 0 < h := by positivity
  have w : (2 : ℝ) ^ (n + 2) * h = 1 := by rw [hh]; field_simp
  set c : ℝ := n + 1 with hc
  have out : ∀ x, x ∉ Icc (c - h) (c + h) → peak n x = 0 := by
    intro x hx
    refine peak_zero ?_
    by_contra k
    rw [not_le, abs_lt] at k
    exact hx ⟨by linarith [k.1], by linarith [k.2]⟩
  constructor
  · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (c - h) (c + h))
      (fun x hx => out x hx), integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith),
      ← intervalIntegral.integral_add_adjacent_intervals (b := c)
        ((peak_cont n).intervalIntegrable _ _) ((peak_cont n).intervalIntegrable _ _)]
    have l : ∫ x in (c - h)..c, peak n x = h / 2 := by
      rw [intervalIntegral.integral_congr (g := fun x => (2 : ℝ) ^ (n + 2) * (x - (c - h)))]
      · rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_sub_right (fun x => x), integral_id]
        linear_combination h / 2 * w
      · intro x hx
        rw [uIcc_of_le (by linarith)] at hx
        have : 0 ≤ (2 : ℝ) ^ (n + 2) * (x - (c - h)) :=
          mul_nonneg (by positivity) (by linarith [hx.1])
        simp only [peak]
        rw [abs_of_nonpos (by linarith [hx.2]), max_eq_right (by linarith)]
        linarith
    have r : ∫ x in c..(c + h), peak n x = h / 2 := by
      rw [intervalIntegral.integral_congr (g := fun x => (2 : ℝ) ^ (n + 2) * ((c + h) - x))]
      · rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_sub_left (fun x => x), integral_id]
        linear_combination h / 2 * w
      · intro x hx
        rw [uIcc_of_le (by linarith)] at hx
        have : 0 ≤ (2 : ℝ) ^ (n + 2) * ((c + h) - x) :=
          mul_nonneg (by positivity) (by linarith [hx.2])
        simp only [peak]
        rw [abs_of_nonneg (by linarith [hx.1]), max_eq_right (by linarith)]
        linarith
    rw [l, r, hh]
    field_simp
    ring
  · exact (peak_cont n).integrable_of_hasCompactSupport (HasCompactSupport.intro isCompact_Icc out)

theorem f_area {b : ℝ} (hb : 1 ≤ b) : ∫ x in (1 : ℝ)..b, f x < 1 / 2 := by
  obtain ⟨N, hN⟩ := exists_nat_ge b
  have e : ∫ x in (1 : ℝ)..b, f x = ∑ n ∈ Finset.range N, ∫ x in (1 : ℝ)..b, peak n x := by
    rw [← intervalIntegral.integral_finsetSum
      fun n _ => (peak_cont n).intervalIntegrable _ _]
    refine intervalIntegral.integral_congr fun x hx => f_eq N ?_
    rw [uIcc_of_le hb] at hx
    exact hx.2.trans hN
  have le : ∀ n, ∫ x in (1 : ℝ)..b, peak n x ≤ 1 / 2 * (1 / 2 ^ (n + 1)) := by
    intro n
    rw [← (peak_area n).1, intervalIntegral.integral_of_le hb]
    exact setIntegral_le_integral (peak_area n).2 (Eventually.of_forall (peak_nonneg n))
  have s : ∀ N : ℕ, ∑ n ∈ Finset.range N, (1 / 2 * (1 / 2 ^ (n + 1)) : ℝ) =
      1 / 2 * (1 - 1 / 2 ^ N) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ih]; field_simp; ring
  rw [e]
  refine (Finset.sum_le_sum fun n _ => le n).trans_lt ?_
  rw [s]
  have : (0 : ℝ) < 1 / 2 ^ N := by positivity
  linarith

/-- At every `x` the sum of the peaks converges, for all but finitely many are `0` there. -/
theorem f_sum (x : ℝ) : HasSum (fun n => peak n x) (f x) := by
  obtain ⟨N, hN⟩ := exists_nat_ge x
  rw [f_eq N hN]
  refine hasSum_sum_of_ne_finset_zero fun n hn => peak_far ?_
  rw [Finset.mem_range, not_lt] at hn
  have : (N : ℝ) ≤ n := by exact_mod_cast hn
  rw [abs_of_nonpos (by linarith)]
  linarith

theorem f_nat' (n : ℕ) (hn : 1 ≤ n) : f n = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  push_cast
  exact f_nat m

/-- The areas of the peaks add up to `1/2`. -/
theorem areas : HasSum (fun n : ℕ => ∫ x : ℝ, peak n x) (1 / 2) := by
  have h := (hasSum_geometric_two' (1 / 2 : ℝ))
  refine h.congr_fun fun n => ?_
  rw [(peak_area n).1, pow_succ]
  field_simp

/-- The claim `m9`. -/
theorem certificate :
    -- (1) the sum from `n = 2` on has a value if and only if `p > 1`
    (∀ p : ℝ, 0 < p →
      ((Summable fun n : ℕ => 1 / ((n + 2 : ℝ) * Real.log (n + 2) ^ p)) ↔ 1 < p)) ∧
    -- the steps: the function falls; its areas for `p > 1` and for `p = 1`; the case `p < 1`
    (∀ p : ℝ, 0 < p → AntitoneOn (fun x : ℝ => 1 / (x * Real.log x ^ p)) (Ici 2)) ∧
    (∀ p : ℝ, 1 < p → ∀ b : ℝ, 2 ≤ b →
      ∫ x in (2 : ℝ)..b, 1 / (x * Real.log x ^ p) < Real.log 2 ^ (1 - p) / (p - 1)) ∧
    (∀ b : ℝ, 2 ≤ b →
      ∫ x in (2 : ℝ)..b, 1 / (x * Real.log x ^ (1 : ℝ)) =
        Real.log (Real.log b) - Real.log (Real.log 2)) ∧
    Tendsto (fun n : ℕ => Real.log (Real.log (2 + n)) - Real.log (Real.log 2)) atTop atTop ∧
    (∀ p : ℝ, p < 1 → ∀ n : ℕ, 3 ≤ n →
      1 / ((n : ℝ) * Real.log n ^ (1 : ℝ)) < 1 / ((n : ℝ) * Real.log n ^ p)) ∧
    -- (2) a function with peaks
    (∃ f : ℝ → ℝ, Continuous f ∧ (∀ x, 0 ≤ f x) ∧ (∀ n : ℕ, 1 ≤ n → f n = 1) ∧
      ∀ b : ℝ, 1 ≤ b → ∫ x in (1 : ℝ)..b, f x < 1) ∧
    -- the function of the solution: `peak m` is the triangle over `n = m + 1`. It has the height `1`
    -- in the middle `n` of its base, which has the width `2^(-n)`, falls evenly to both sides, and is
    -- `0` outside
    (∀ m : ℕ, peak m (m + 1) = 1 ∧
      (∀ x : ℝ, |x - (m + 1)| ≤ 1 / 2 * (1 / 2 ^ (m + 1)) →
        peak m x = 1 - |x - (m + 1)| / (1 / 2 * (1 / 2 ^ (m + 1)))) ∧
      ∀ x : ℝ, 1 / 2 * (1 / 2 ^ (m + 1)) ≤ |x - (m + 1)| → peak m x = 0) ∧
    -- its area is half of `2^(-n)`, and all these areas together are `1/2`, less than `1`
    (∀ m : ℕ, ∫ x : ℝ, peak m x = 1 / 2 * (1 / 2 ^ (m + 1))) ∧
    HasSum (fun m : ℕ => ∫ x : ℝ, peak m x) (1 / 2) ∧
    -- `f` is the sum of the triangles; it is continuous, not negative, `1` at `1, 2, 3, …`, and its
    -- areas stay below `1`, although the sum `f 1 + f 2 + ⋯` has no value
    (∀ x : ℝ, HasSum (fun m => peak m x) (f x)) ∧ Continuous f ∧ (∀ x, 0 ≤ f x) ∧
    (∀ n : ℕ, 1 ≤ n → f n = 1) ∧ (∀ b : ℝ, 1 ≤ b → ∫ x in (1 : ℝ)..b, f x < 1) ∧
    ¬ Summable fun n : ℕ => f (n + 1) := by
  have base (m : ℕ) : (1 / 2 * (1 / 2 ^ (m + 1)) : ℝ) = 1 / 2 ^ (m + 2) := by
    rw [pow_succ _ (m + 1)]
    field_simp
  refine ⟨fun p hp => ?_, fun p hp => F_anti hp, fun p hp b hb => area_lt hp hb,
    fun b hb => area_one hb, tendsto_atTop_add_const_right _ _ loglog, fun p hp n hn => compare hp hn,
    ⟨f, f_cont, fun x => tsum_nonneg fun n => peak_nonneg n x, f_nat', fun b hb =>
      (f_area hb).trans (by norm_num)⟩, fun m => ⟨by simp [peak], fun x hx => ?_, fun x hx => ?_⟩,
    fun m => (peak_area m).1, areas, f_sum, f_cont, fun x => tsum_nonneg fun n => peak_nonneg n x,
    f_nat', fun b hb => (f_area hb).trans (by norm_num), fun h => ?_⟩
  · simp only [add_comm _ (2 : ℝ)]
    change (Summable fun n : ℕ => F p (2 + n)) ↔ 1 < p
    refine ⟨fun s => ?_, conv⟩
    by_contra h
    rcases (not_lt.1 h).lt_or_eq with h | rfl
    · exact div_lt h s
    · exact div_one s
  · rw [base] at hx ⊢
    have w : |x - (m + 1)| / (1 / 2 ^ (m + 2)) = 2 ^ (m + 2) * |x - (m + 1)| := by field_simp
    rw [le_div_iff₀ (by positivity)] at hx
    rw [peak, w, max_eq_right (by linarith)]
  · rw [base] at hx
    exact peak_zero hx
  · have t := h.tendsto_atTop_zero
    simp only [f_nat] at t
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds t)

end Arche.Developments.UnderTheBell.Claim9
