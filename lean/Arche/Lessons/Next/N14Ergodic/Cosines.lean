import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Dynamics.Ergodic.AddCircle
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic
import Arche.Lessons.Next.N14Ergodic.BoundedSums

/-!
Sums of cosines along two motions of the circle. For the turn by one radian the cosine is a
difference `g - g ∘ R` and the sums stay bounded. For the doubling map the sums of the functions
`cos(2π 2^k x)` have the length `√(n/2)`, and the cosine is no difference.
-/

open MeasureTheory Filter Topology Finset
open scoped Real InnerProductSpace

noncomputable section
namespace Arche.Lessons.Next.N14Ergodic.Cosines

/-! ### Turning by one radian -/

/-- `g(t) = -sin(t - θ/2) / (2 sin(θ/2))`. The text has `θ = 1`, and `θ = 2` for the squares. -/
def g (θ t : ℝ) : ℝ := -(Real.sin (t - θ / 2) / (2 * Real.sin (θ / 2)))

/-- `cos t` is the difference `g(t) - g(t + θ)`. -/
lemma diff {θ : ℝ} (h : Real.sin (θ / 2) ≠ 0) (t : ℝ) : Real.cos t = g θ t - g θ (t + θ) := by
  have e : t + θ - θ / 2 = t + θ / 2 := by ring
  rw [g, g, e, Real.sin_add, Real.sin_sub]
  field_simp
  ring

/-- The sums telescope. -/
lemma sum_cos {θ : ℝ} (h : Real.sin (θ / 2) ≠ 0) (n : ℕ) : ∑ i ∈ range n, Real.cos ((i + 1) * θ)
    = Real.sin ((n + 1 / 2) * θ) / (2 * Real.sin (θ / 2)) - 1 / 2 := by
  have tel : ∑ i ∈ range n, Real.cos ((i + 1) * θ) = g θ θ - g θ ((n + 1) * θ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih, diff h]
      push_cast
      rw [show ((n : ℝ) + 1) * θ + θ = (n + 1 + 1) * θ by ring]
      ring
  rw [tel, g, g, show θ - θ / 2 = θ / 2 by ring,
    show ((n : ℝ) + 1) * θ - θ / 2 = (n + 1 / 2) * θ by ring]
  field_simp
  ring

/-- The function `g` on the circle `ℝ/2πℤ`. -/
def G (p : Real.Angle) : ℝ := -(Real.Angle.sin (p - ((1 / 2 : ℝ) : Real.Angle)) / (2 * Real.sin (1 / 2)))

lemma G_coe (t : ℝ) : G t = g 1 t := by
  rw [G, g, ← Real.Angle.coe_sub, Real.Angle.sin_coe]

/-- `sin(1/2)` to three places. -/
lemma sin_half : 0.4794 < Real.sin (1 / 2) ∧ Real.sin (1 / 2) < 0.4795 := by
  have a := Real.sin_gt_sub_cube (show (0 : ℝ) < 1 / 4 by norm_num)
  have b := abs_le.1 (Real.sin_bound (show |(1 / 8 : ℝ)| ≤ 1 by rw [abs_of_pos] <;> norm_num))
  have b0 := Real.sin_gt_sub_cube (show (0 : ℝ) < 1 / 8 by norm_num)
  have c := abs_le.1 (Real.sin_bound (show |(1 / 2 : ℝ)| ≤ 1 by rw [abs_of_pos] <;> norm_num))
  rw [abs_of_pos (by norm_num)] at b c
  have e1 : Real.sin (1 / 2) = 2 * Real.sin (1 / 4) * Real.cos (1 / 4) := by
    rw [← Real.sin_two_mul]; norm_num
  have e2 : Real.cos (1 / 4) = 1 - 2 * Real.sin (1 / 8) ^ 2 := by
    rw [show (1 / 4 : ℝ) = 2 * (1 / 8) by norm_num, Real.cos_two_mul, Real.cos_sq']; ring
  constructor
  · have s8 : Real.sin (1 / 8) ≤ 0.124676 := by norm_num at b ⊢; linarith [b.2]
    have s80 : 0 ≤ Real.sin (1 / 8) := by norm_num at b0 ⊢; linarith
    have c4 : 0.9689 ≤ Real.cos (1 / 4) := by rw [e2]; norm_num at s8 ⊢; nlinarith
    have s4 : 0.247395 ≤ Real.sin (1 / 4) := by norm_num at a ⊢; linarith
    rw [e1]
    have := mul_le_mul s4 c4 (by norm_num) (le_trans (by norm_num) s4)
    norm_num at this ⊢
    linarith
  · norm_num at c ⊢
    linarith [c.2]

/-- `1/(2 sin(1/2))` lies between `1.0427` and `1.043`. -/
lemma factor : 1.0427 < 1 / (2 * Real.sin (1 / 2)) ∧ 1 / (2 * Real.sin (1 / 2)) < 1.043 := by
  obtain ⟨a, b⟩ := sin_half
  have p : 0 < 2 * Real.sin (1 / 2) := by linarith
  constructor
  · rw [lt_div_iff₀ p]; norm_num at a b ⊢; linarith
  · rw [div_lt_iff₀ p]; norm_num at a b ⊢; linarith

/-- The first part of the example: the turn by one radian. -/
theorem turning :
    (∀ p : Real.Angle, G p - G (p + ((1 : ℝ) : Real.Angle)) = p.cos) ∧
    (∀ n : ℕ, ∑ i ∈ range n, Real.cos ((i : ℝ) + 1)
      = Real.sin (n + 1 / 2) / (2 * Real.sin (1 / 2)) - 1 / 2) ∧
    (∀ n : ℕ, -1.543 < ∑ i ∈ range n, Real.cos ((i : ℝ) + 1) ∧
      ∑ i ∈ range n, Real.cos ((i : ℝ) + 1) < 0.543) ∧
    (-0.352 < ∑ i ∈ range 1000000, Real.cos ((i : ℝ) + 1) ∧
      ∑ i ∈ range 1000000, Real.cos ((i : ℝ) + 1) < -0.351) ∧
    (∀ n : ℕ, |(∑ i ∈ range n, Real.cos ((i : ℝ) + 1)) / n| ≤ 1.543 / n) ∧
    Tendsto (fun n : ℕ => (∑ i ∈ range n, Real.cos ((i : ℝ) + 1)) / n) atTop (𝓝 0) ∧
    ∫ t in (0 : ℝ)..2 * π, Real.cos t = 0 := by
  have s0 : Real.sin (1 / 2) ≠ 0 := by linarith [sin_half.1, (by norm_num : (0 : ℝ) < 0.4794)]
  have sum (n : ℕ) : ∑ i ∈ range n, Real.cos ((i : ℝ) + 1)
      = Real.sin (n + 1 / 2) / (2 * Real.sin (1 / 2)) - 1 / 2 := by
    simpa only [mul_one] using sum_cos s0 n
  obtain ⟨f1, f2⟩ := factor
  have bd (n : ℕ) : -1.543 < ∑ i ∈ range n, Real.cos ((i : ℝ) + 1) ∧
      ∑ i ∈ range n, Real.cos ((i : ℝ) + 1) < 0.543 := by
    rw [sum, div_eq_mul_one_div]
    have a := Real.neg_one_le_sin (n + 1 / 2)
    have b := Real.sin_le_one (n + 1 / 2)
    generalize 1 / (2 * Real.sin (1 / 2)) = c at *
    norm_num at f1 f2 ⊢
    constructor <;> nlinarith
  have avg (n : ℕ) : |(∑ i ∈ range n, Real.cos ((i : ℝ) + 1)) / n| ≤ 1.543 / n := by
    rw [abs_div, Nat.abs_cast]
    refine div_le_div_of_nonneg_right (abs_le.2 ⟨(bd n).1.le, (bd n).2.le.trans (by norm_num)⟩)
      n.cast_nonneg
  refine ⟨fun p => ?_, sum, bd, ?_, avg, squeeze_zero_norm avg
    (tendsto_const_div_atTop_nhds_zero_nat _), by simp⟩
  · induction p using Real.Angle.induction_on with
    | _ t => rw [← Real.Angle.coe_add, G_coe, G_coe, Real.Angle.cos_coe, ← diff s0]
  · -- a million and a half is `159155` turns and a rest `r = 0.14243…`
    rw [sum, div_eq_mul_one_div]
    have r : Real.sin ((1000000 : ℕ) + 1 / 2) = Real.sin (1000000.5 - (159155 : ℕ) * (2 * π)) := by
      rw [Real.sin_sub_nat_mul_two_pi]; norm_num
    have r1 : 0.142435 < 1000000.5 - (159155 : ℕ) * (2 * π) := by
      have := Real.pi_lt_d20
      norm_num at this ⊢; linarith
    have r2 : 1000000.5 - (159155 : ℕ) * (2 * π) < 0.1425 := by
      have := Real.pi_gt_d20
      norm_num at this ⊢; linarith
    rw [r]
    generalize 1000000.5 - (159155 : ℕ) * (2 * π) = x at *
    have x0 : 0 < x := lt_trans (by norm_num) r1
    have lo := Real.sin_gt_sub_cube x0
    have up := Real.sin_lt x0
    have cube : x ^ 3 ≤ 0.1425 ^ 3 := pow_le_pow_left₀ x0.le r2.le 3
    have lo' : 0.14195 < Real.sin x := by norm_num at r1 cube ⊢; linarith
    have up' : Real.sin x < 0.1425 := up.trans r2
    generalize 1 / (2 * Real.sin (1 / 2)) = c at *
    norm_num at f1 f2 lo' up' ⊢
    constructor <;> nlinarith

/-- The second part of the example: the squares of the cosines. The function `cos² - 1/2` is a
difference, the sum differs from `n/2` by a bounded number, and the average tends to `1/2`. -/
theorem squares :
    (∀ t : ℝ, Real.cos t ^ 2 = 1 / 2 + (g 2 (2 * t) / 2 - g 2 (2 * (t + 1)) / 2)) ∧
    (∀ n : ℕ, ∑ i ∈ range n, Real.cos ((i : ℝ) + 1) ^ 2
      = n / 2 + (Real.sin (2 * n + 1) / (2 * Real.sin 1) - 1 / 2) / 2) ∧
    (∃ C : ℝ, ∀ n : ℕ, |∑ i ∈ range n, Real.cos ((i : ℝ) + 1) ^ 2 - n / 2| ≤ C) ∧
    Tendsto (fun n : ℕ => (∑ i ∈ range n, Real.cos ((i : ℝ) + 1) ^ 2) / n) atTop (𝓝 (1 / 2)) := by
  have p1 : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have s0 : Real.sin (2 / 2) ≠ 0 := by rw [div_self two_ne_zero]; exact p1.ne'
  have sum (n : ℕ) : ∑ i ∈ range n, Real.cos ((i : ℝ) + 1) ^ 2
      = n / 2 + (Real.sin (2 * n + 1) / (2 * Real.sin 1) - 1 / 2) / 2 := by
    have h := sum_cos s0 n
    rw [div_self two_ne_zero, show ((n : ℝ) + 1 / 2) * 2 = 2 * n + 1 by ring] at h
    simp only [Real.cos_sq, sum_add_distrib, ← sum_div, sum_const, card_range, nsmul_eq_mul]
    rw [← h, sum_congr rfl fun i _ => by rw [mul_comm (2 : ℝ)]]
    ring
  have bd (n : ℕ) : |∑ i ∈ range n, Real.cos ((i : ℝ) + 1) ^ 2 - n / 2|
      ≤ (1 / (2 * Real.sin 1) + 1 / 2) / 2 := by
    rw [sum, add_sub_cancel_left, abs_div, abs_two]
    refine div_le_div_of_nonneg_right ((abs_sub _ _).trans ?_) zero_le_two
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.sin 1), abs_of_pos (one_half_pos (α := ℝ))]
    gcongr
    exact Real.abs_sin_le_one _
  refine ⟨fun t => ?_, sum, ⟨_, bd⟩, ?_⟩
  · rw [Real.cos_sq, diff s0 (2 * t), show 2 * t + 2 = 2 * (t + 1) by ring]; ring
  · have z : Tendsto (fun n : ℕ => (∑ i ∈ range n, Real.cos ((i : ℝ) + 1) ^ 2 - n / 2) / n)
        atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n => ?_)
        (tendsto_const_div_atTop_nhds_zero_nat ((1 / (2 * Real.sin 1) + 1 / 2) / 2))
      rw [norm_div, Real.norm_natCast]
      exact div_le_div_of_nonneg_right (bd n) n.cast_nonneg
    have := z.const_add (1 / 2)
    rw [add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
    ring

/-! ### Doubling -/

/-- The doubling map of `ℝ/ℤ`. -/
def D (p : UnitAddCircle) : UnitAddCircle := 2 • p

/-- The function `cos 2πx` on `ℝ/ℤ`. -/
def F (p : UnitAddCircle) : ℝ := (AddCircle.fourier 1 p : ℂ).re

lemma F_coe (x : ℝ) : F x = Real.cos (2 * π * x) := by
  rw [F, AddCircle.fourier_coe_apply]
  have : 2 * (π : ℂ) * Complex.I * (1 : ℤ) * x / (1 : ℝ) = ((2 * π * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_ofReal_mul_I_re]

lemma D_coe (k : ℕ) (x : ℝ) : D^[k] (x : UnitAddCircle) = ((2 ^ k * x : ℝ) : UnitAddCircle) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, D, ← AddCircle.coe_nsmul]
    congr 1
    rw [nsmul_eq_mul, pow_succ]; push_cast; ring

lemma D_pres : MeasurePreserving D volume volume :=
  (AddCircle.ergodic_nsmul (T := 1) one_lt_two).toMeasurePreserving

/-- `f(D^k(x)) = cos(2π 2^k x)`. -/
lemma FD_coe (k : ℕ) (x : ℝ) : F (D^[k] (x : UnitAddCircle)) = Real.cos (2 * π * (2 ^ k * x)) := by
  rw [D_coe, F_coe]

lemma FD_cont (k : ℕ) : Continuous fun p => F (D^[k] p) := by
  have hD : Continuous D := by unfold D; fun_prop
  exact (Complex.continuous_re.comp (AddCircle.fourier 1).continuous).comp (hD.iterate k)

lemma FD_le (k : ℕ) (p : UnitAddCircle) : ‖F (D^[k] p)‖ ≤ 1 := by
  induction p using QuotientAddGroup.induction_on with
  | H x => exact (congrArg norm (FD_coe k x)).trans_le (Real.abs_cos_le_one _)

lemma FD_mem (k : ℕ) : MemLp (fun p => F (D^[k] p)) 2 (volume : Measure UnitAddCircle) :=
  MemLp.of_bound (FD_cont k).aestronglyMeasurable 1 (Eventually.of_forall (FD_le k))

/-- `∫ cos(2πNx) dx` over a period, for a whole number `N`. -/
lemma int_cos (N : ℤ) : ∫ x in (0 : ℝ)..1, Real.cos (2 * π * (N * x)) = if N = 0 then 1 else 0 := by
  split_ifs with h
  · simp [h]
  · have c : 2 * π * N ≠ 0 := mul_ne_zero Real.two_pi_pos.ne' (by exact_mod_cast h)
    simp only [← mul_assoc]
    rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) c, integral_cos, mul_one,
      mul_zero, Real.sin_zero, show 2 * π * N = ((2 * N : ℤ) : ℝ) * π by push_cast; ring,
      Real.sin_int_mul_pi, sub_zero, smul_zero]

/-- The functions `f ∘ D^k` are perpendicular to each other and have the length `1/√2`. -/
lemma perp (j k : ℕ) : ∫ p : UnitAddCircle, F (D^[j] p) * F (D^[k] p) = if j = k then 1 / 2 else 0 := by
  rw [← UnitAddCircle.intervalIntegral_preimage 0, zero_add]
  have e (x : ℝ) : F (D^[j] (x : UnitAddCircle)) * F (D^[k] (x : UnitAddCircle))
      = (Real.cos (2 * π * (((2 ^ j - 2 ^ k : ℤ) : ℝ) * x))
        + Real.cos (2 * π * (((2 ^ j + 2 ^ k : ℤ) : ℝ) * x))) / 2 := by
    have := Real.two_mul_cos_mul_cos (2 * π * (2 ^ j * x)) (2 * π * (2 ^ k * x))
    rw [FD_coe, FD_coe]
    push_cast
    rw [show 2 * π * ((2 ^ j - 2 ^ k) * x) = 2 * π * (2 ^ j * x) - 2 * π * (2 ^ k * x) by ring,
      show 2 * π * ((2 ^ j + 2 ^ k) * x) = 2 * π * (2 ^ j * x) + 2 * π * (2 ^ k * x) by ring]
    linarith
  simp only [e]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), int_cos, int_cos,
    ite_eq_right (show (2 ^ j + 2 ^ k : ℤ) ≠ 0 by positivity), add_zero]
  have : (2 ^ j - 2 ^ k : ℤ) = 0 ↔ j = k := by
    rw [sub_eq_zero]
    exact ⟨fun h => Int.pow_right_injective (a := 2) (by norm_num) h, fun h => h ▸ rfl⟩
  simp only [this]
  split_ifs <;> simp

/-- The sum of the first `n` of them has the length `√(n/2)`. -/
lemma sum_sq (n : ℕ) : ∫ p : UnitAddCircle, (∑ k ∈ range n, F (D^[k] p)) ^ 2 = n / 2 := by
  have int (j k : ℕ) : Integrable (fun p : UnitAddCircle => F (D^[j] p) * F (D^[k] p)) :=
    Integrable.of_bound ((FD_cont j).mul (FD_cont k)).aestronglyMeasurable 1
      (Eventually.of_forall fun p => by
        rw [norm_mul]
        nlinarith [FD_le j p, FD_le k p, norm_nonneg (F (D^[j] p)), norm_nonneg (F (D^[k] p))])
  simp only [pow_two, sum_mul_sum]
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => int j k]
  simp only [integral_finsetSum _ fun k _ => int _ k, perp]
  rw [sum_congr rfl fun j hj => by rw [sum_ite_eq, ite_eq_left hj], sum_const, card_range,
    nsmul_eq_mul]
  ring

/-- The motion of `L²` that belongs to `D`. -/
def U : Lp ℝ 2 (volume : Measure UnitAddCircle) →ₗᵢ[ℝ] Lp ℝ 2 (volume : Measure UnitAddCircle) :=
  Lp.compMeasurePreservingₗᵢ ℝ D D_pres

lemma U_toLp {u : UnitAddCircle → ℝ} (hu : MemLp u 2) :
    U (hu.toLp u) = (hu.comp_measurePreserving D_pres).toLp (u ∘ D) :=
  Lp.toLp_compMeasurePreserving hu D_pres

lemma U_pow (k : ℕ) : (U.toLinearMap ^ k) ((FD_mem 0).toLp _) = (FD_mem k).toLp _ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih]
    exact U_toLp (FD_mem k)

lemma inner_FD (j k : ℕ) : ⟪(FD_mem j).toLp _, (FD_mem k).toLp _⟫_ℝ = if j = k then (1 / 2 : ℝ) else 0 := by
  rw [← perp j k, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(FD_mem j).coeFn_toLp, (FD_mem k).coeFn_toLp] with p h1 h2
  rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]

lemma norm_sq (n : ℕ) :
    ‖∑ k ∈ range n, (U.toLinearMap ^ k) ((FD_mem 0).toLp _)‖ ^ 2 = n / 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp only [inner_sum, U_pow, inner_FD]
  rw [sum_congr rfl fun j hj => by rw [sum_ite_eq, ite_eq_left hj], sum_const, card_range,
    nsmul_eq_mul]
  ring

/-- There is no `g` in `L²` with `f = g - g ∘ D`. -/
lemma no_diff : ¬∃ u : UnitAddCircle → ℝ, MemLp u 2 volume ∧ F =ᵐ[volume] fun p => u p - u (D p) := by
  rintro ⟨u, hu, e⟩
  have eq : (FD_mem 0).toLp _ = hu.toLp u - U.toLinearMap (hu.toLp u) := by
    refine Eq.trans ?_ (congrArg (hu.toLp u - ·) (U_toLp hu)).symm
    rw [← MemLp.toLp_sub]
    exact MemLp.toLp_congr _ _ e
  obtain ⟨B, hB⟩ := (BoundedSums.bounded_sums U.toLinearMap U.norm_map _).2 ⟨_, eq⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * B ^ 2)
  have n1 : 1 ≤ n := by
    have : (0 : ℝ) < n := (by positivity : (0 : ℝ) ≤ 2 * B ^ 2).trans_lt hn
    exact_mod_cast this
  have := pow_le_pow_left₀ (norm_nonneg _) (hB n n1) 2
  rw [norm_sq] at this
  linarith

/-- The third part of the example: the doubling map. -/
theorem doubling :
    (∀ (k : ℕ) (x : ℝ), F (D^[k] (x : UnitAddCircle)) = Real.cos (2 * π * (2 ^ k * x))) ∧
    (∀ j k : ℕ, j ≠ k → ∫ p : UnitAddCircle, F (D^[j] p) * F (D^[k] p) = 0) ∧
    (∀ k : ℕ, √(∫ p : UnitAddCircle, F (D^[k] p) ^ 2) = 1 / √2) ∧
    (∀ n : ℕ, √(∫ p : UnitAddCircle, (∑ k ∈ range n, F (D^[k] p)) ^ 2) = √(n / 2)) ∧
    (¬∃ u : UnitAddCircle → ℝ, MemLp u 2 volume ∧ F =ᵐ[volume] fun p => u p - u (D p)) ∧
    ∫ p : UnitAddCircle, F p = 0 ∧
    (∀ n : ℕ, 1 ≤ n → √(∫ p : UnitAddCircle, ((∑ k ∈ range n, F (D^[k] p)) / n) ^ 2)
      = 1 / √(2 * n)) ∧
    Tendsto (fun n : ℕ => √(∫ p : UnitAddCircle, ((∑ k ∈ range n, F (D^[k] p)) / n) ^ 2))
      atTop (𝓝 0) := by
  have avg (n : ℕ) (hn : 1 ≤ n) :
      √(∫ p : UnitAddCircle, ((∑ k ∈ range n, F (D^[k] p)) / n) ^ 2) = 1 / √(2 * n) := by
    have : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    simp only [div_pow]
    rw [integral_div, sum_sq, ← Real.sqrt_one, ← Real.sqrt_div zero_le_one]
    congr 1
    field_simp
  refine ⟨FD_coe, fun j k h => by rw [perp, ite_eq_right h], fun k => ?_, fun n => by rw [sum_sq],
    no_diff, ?_, avg, ?_⟩
  · simp only [pow_two]
    rw [perp, ite_eq_left rfl, Real.sqrt_div zero_le_one, Real.sqrt_one]
  · rw [← UnitAddCircle.intervalIntegral_preimage 0, zero_add]
    simp only [F_coe]
    have := int_cos 1
    rw [ite_eq_right one_ne_zero] at this
    simpa only [Int.cast_one, one_mul] using this
  · have t : Tendsto (fun n : ℕ => 1 / √(2 * (n : ℝ))) atTop (𝓝 0) :=
      (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)))
    refine t.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn using (avg n hn).symm

/-- `ana.orbit-means.eg-cosines`. All three parts: the turn by one radian, the squares of the
cosines, and the doubling map. -/
theorem cosines :
    ((∀ p : Real.Angle, G p - G (p + ((1 : ℝ) : Real.Angle)) = p.cos) ∧
      (∀ n : ℕ, ∑ i ∈ range n, Real.cos ((i : ℝ) + 1)
        = Real.sin (n + 1 / 2) / (2 * Real.sin (1 / 2)) - 1 / 2) ∧
      (∀ n : ℕ, -1.543 < ∑ i ∈ range n, Real.cos ((i : ℝ) + 1) ∧
        ∑ i ∈ range n, Real.cos ((i : ℝ) + 1) < 0.543) ∧
      (-0.352 < ∑ i ∈ range 1000000, Real.cos ((i : ℝ) + 1) ∧
        ∑ i ∈ range 1000000, Real.cos ((i : ℝ) + 1) < -0.351) ∧
      (∀ n : ℕ, |(∑ i ∈ range n, Real.cos ((i : ℝ) + 1)) / n| ≤ 1.543 / n) ∧
      Tendsto (fun n : ℕ => (∑ i ∈ range n, Real.cos ((i : ℝ) + 1)) / n) atTop (𝓝 0) ∧
      ∫ t in (0 : ℝ)..2 * π, Real.cos t = 0) ∧
    ((∀ t : ℝ, Real.cos t ^ 2 = 1 / 2 + (g 2 (2 * t) / 2 - g 2 (2 * (t + 1)) / 2)) ∧
      (∀ n : ℕ, ∑ i ∈ range n, Real.cos ((i : ℝ) + 1) ^ 2
        = n / 2 + (Real.sin (2 * n + 1) / (2 * Real.sin 1) - 1 / 2) / 2) ∧
      (∃ C : ℝ, ∀ n : ℕ, |∑ i ∈ range n, Real.cos ((i : ℝ) + 1) ^ 2 - n / 2| ≤ C) ∧
      Tendsto (fun n : ℕ => (∑ i ∈ range n, Real.cos ((i : ℝ) + 1) ^ 2) / n) atTop (𝓝 (1 / 2))) ∧
    ((∀ (k : ℕ) (x : ℝ), F (D^[k] (x : UnitAddCircle)) = Real.cos (2 * π * (2 ^ k * x))) ∧
      (∀ j k : ℕ, j ≠ k → ∫ p : UnitAddCircle, F (D^[j] p) * F (D^[k] p) = 0) ∧
      (∀ k : ℕ, √(∫ p : UnitAddCircle, F (D^[k] p) ^ 2) = 1 / √2) ∧
      (∀ n : ℕ, √(∫ p : UnitAddCircle, (∑ k ∈ range n, F (D^[k] p)) ^ 2) = √(n / 2)) ∧
      (¬∃ u : UnitAddCircle → ℝ, MemLp u 2 volume ∧ F =ᵐ[volume] fun p => u p - u (D p)) ∧
      ∫ p : UnitAddCircle, F p = 0 ∧
      (∀ n : ℕ, 1 ≤ n → √(∫ p : UnitAddCircle, ((∑ k ∈ range n, F (D^[k] p)) / n) ^ 2)
        = 1 / √(2 * n)) ∧
      Tendsto (fun n : ℕ => √(∫ p : UnitAddCircle, ((∑ k ∈ range n, F (D^[k] p)) / n) ^ 2))
        atTop (𝓝 0)) :=
  ⟨turning, squares, doubling⟩

end Arche.Lessons.Next.N14Ergodic.Cosines
