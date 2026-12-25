import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic

set_option autoImplicit false

/-!
# The operator that integrates from the left end

Certificate for `x.ana.operators.volterra.solution`. The space `V` is `C(Icc 0 1, ℝ)` with Mathlib's
norm, the maximum of `|f|`. To write the integral, a function on `[0,1]` is extended to the line by
its values at the two ends. For `x ∈ [0,1]` the integral from `0` to `x` uses only the values on
`[0,1]`.
-/

namespace Arche.Lessons.First.W5Operators.Volterra

open Set MeasureTheory intervalIntegral
open scoped Nat

/-- The Banach space of the continuous real functions on `[0,1]`. -/
abbrev V := C(Icc (0 : ℝ) 1, ℝ)

/-- The function `f`, extended to the line by its values at the ends. -/
noncomputable def ext (f : V) : ℝ → ℝ := IccExtend zero_le_one f

theorem ext_of_mem (f : V) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : ext f s = f ⟨s, hs⟩ :=
  IccExtend_of_mem _ _ hs

theorem continuous_ext (f : V) : Continuous (ext f) := f.continuous.Icc_extend'

theorem integrable_ext (f : V) (a b : ℝ) : IntervalIntegrable (ext f) volume a b :=
  (continuous_ext f).intervalIntegrable a b

theorem abs_ext_le (f : V) (s : ℝ) : |ext f s| ≤ ‖f‖ := f.norm_coe_le_norm _

/-- (a) The estimate `|Tf(x) - Tf(y)| ≤ ‖f‖ |x - y|`. -/
theorem integral_sub_le (f : V) (x y : ℝ) :
    |(∫ s in (0 : ℝ)..x, ext f s) - ∫ s in (0 : ℝ)..y, ext f s| ≤ ‖f‖ * |x - y| := by
  rw [integral_interval_sub_left (integrable_ext f _ _) (integrable_ext f _ _)]
  have h : ‖∫ s in y..x, ext f s‖ ≤ ‖f‖ * |x - y| :=
    norm_integral_le_of_norm_le_const fun s _ => abs_ext_le f s
  exact h

/-- (a) The function `Tf` is continuous. -/
noncomputable def primitive (f : V) : V where
  toFun x := ∫ s in (0 : ℝ)..x, ext f s
  continuous_toFun :=
    (LipschitzWith.of_dist_le_mul (K := ‖f‖₊) fun x y => by
      simpa [Real.dist_eq, Subtype.dist_eq] using integral_sub_le f x y).continuous

/-- (a) The estimate `|Tf(x)| ≤ x ‖f‖`. -/
theorem abs_primitive_le (f : V) (x : Icc (0 : ℝ) 1) : |primitive f x| ≤ x * ‖f‖ := by
  have h := integral_sub_le f x 0
  rw [integral_same, sub_zero, sub_zero, abs_of_nonneg x.2.1, mul_comm] at h
  exact h

/-- (a) The map `T` is linear and bounded. -/
noncomputable def T : V →L[ℝ] V :=
  LinearMap.mkContinuous
    { toFun := primitive
      map_add' := fun f g => by
        ext x
        change ∫ s in (0 : ℝ)..x, (ext f s + ext g s) = _
        exact integral_add (integrable_ext f _ _) (integrable_ext g _ _)
      map_smul' := fun c f => by
        ext x
        change ∫ s in (0 : ℝ)..x, c * ext f s = _
        exact integral_const_mul c _ }
    1 fun f => by
      refine (ContinuousMap.norm_le _ (by positivity)).2 fun x => ?_
      exact (abs_primitive_le f x).trans (mul_le_mul_of_nonneg_right x.2.2 (norm_nonneg f))

theorem T_apply (f : V) (x : Icc (0 : ℝ) 1) : T f x = ∫ s in (0 : ℝ)..x, ext f s := rfl

/-- (b) By induction `|Tⁿf(x)| ≤ xⁿ/n! ‖f‖` for `n ≥ 1`. -/
theorem abs_pow_le (f : V) {n : ℕ} (hn : 1 ≤ n) :
    ∀ x : Icc (0 : ℝ) 1, |(T ^ n) f x| ≤ (x : ℝ) ^ n / n ! * ‖f‖ := by
  induction n, hn using Nat.le_induction with
  | base =>
    intro x
    rw [pow_one, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
    exact abs_primitive_le f x
  | succ n hn ih =>
    intro x
    rw [pow_succ', mul_apply_eq_comp, T_apply]
    have h : ‖∫ s in (0 : ℝ)..x, ext ((T ^ n) f) s‖ ≤ ∫ s in (0 : ℝ)..x, s ^ n / n ! * ‖f‖ := by
      refine norm_integral_le_of_norm_le x.2.1 (Filter.Eventually.of_forall fun s hs => ?_)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.trans x.2.2⟩
      rw [ext_of_mem _ hs']
      exact ih ⟨s, hs'⟩
    refine h.trans_eq ?_
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_div, integral_pow, Nat.factorial_succ]
    push_cast
    field_simp
    simp

/-- (b) For the constant function `1` we have `Tⁿ1(x) = xⁿ/n!`. -/
theorem pow_one_apply (n : ℕ) : ∀ x : Icc (0 : ℝ) 1, (T ^ n) 1 x = (x : ℝ) ^ n / n ! := by
  induction n with
  | zero => intro x; simp
  | succ n ih =>
    intro x
    rw [pow_succ', mul_apply_eq_comp, T_apply]
    have h : ∫ s in (0 : ℝ)..x, ext ((T ^ n) 1) s = ∫ s in (0 : ℝ)..x, s ^ n / n ! := by
      refine integral_congr fun s hs => ?_
      rw [uIcc_of_le x.2.1] at hs
      have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans x.2.2⟩
      simp only [ext_of_mem _ hs']
      exact ih ⟨s, hs'⟩
    rw [h, intervalIntegral.integral_div, integral_pow, Nat.factorial_succ]
    push_cast
    field_simp
    simp

/-- (b) The upper bound `‖Tⁿ‖ ≤ 1/n!`. -/
theorem norm_pow_le {n : ℕ} (hn : 1 ≤ n) : ‖T ^ n‖ ≤ 1 / (n ! : ℝ) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => ?_
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun x => (abs_pow_le f hn x).trans ?_
  have : (x : ℝ) ^ n ≤ 1 := pow_le_one₀ x.2.1 x.2.2
  gcongr

/-- (b) The norm of `Tⁿ` is `1/n!`, by the value of `Tⁿ1` at the right end. -/
theorem norm_pow {n : ℕ} (hn : 1 ≤ n) : ‖T ^ n‖ = 1 / (n ! : ℝ) := by
  refine le_antisymm (norm_pow_le hn) ?_
  have h1 := ((T ^ n) 1).norm_coe_le_norm ⟨1, right_mem_Icc.2 zero_le_one⟩
  rw [pow_one_apply, Real.norm_of_nonneg (by positivity), one_pow] at h1
  have h2 := (T ^ n).le_opNorm 1
  rw [norm_one, mul_one] at h2
  exact h1.trans h2

/-- (a) `‖T‖ = 1`: the bound `|Tf(x)| ≤ x ‖f‖ ≤ ‖f‖`, and `T1(x) = x`. -/
theorem norm_T : ‖T‖ = 1 := by
  refine le_antisymm (LinearMap.mkContinuous_norm_le _ zero_le_one _) ?_
  have h1 := (T 1).norm_coe_le_norm ⟨1, right_mem_Icc.2 zero_le_one⟩
  have h3 := pow_one_apply 1 ⟨1, right_mem_Icc.2 zero_le_one⟩
  rw [pow_one] at h3
  rw [h3] at h1
  have h2 := T.le_opNorm 1
  rw [norm_one, mul_one] at h2
  simpa using h1.trans h2

section Series

/-! For part (c) only the bounds `‖Rⁿ‖ ≤ 1/n!` for a bounded linear map `R` of a Banach space `E`
matter. -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {R : E →L[ℝ] E}

/-- (c) The series `∑ λⁿRⁿ` converges absolutely. -/
theorem summable_norm_series (hR : ∀ n : ℕ, 1 ≤ n → ‖R ^ n‖ ≤ 1 / (n ! : ℝ)) (l : ℝ) :
    Summable fun n : ℕ => ‖l ^ n • R ^ n‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    (Real.summable_pow_div_factorial |l|)
  rw [norm_smul, _root_.norm_pow, Real.norm_eq_abs, div_eq_mul_one_div]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases n.eq_zero_or_pos with rfl | hn
  · simpa [ContinuousLinearMap.one_def] using ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := E)
  · exact hR n hn

/-- (c) The sum `S` of the series `∑ λⁿRⁿ` in the Banach space `L(E)`. -/
noncomputable def S (R : E →L[ℝ] E) (l : ℝ) : E →L[ℝ] E := ∑' n : ℕ, l ^ n • R ^ n

variable [CompleteSpace E]

theorem summable_series (hR : ∀ n : ℕ, 1 ≤ n → ‖R ^ n‖ ≤ 1 / (n ! : ℝ)) (l : ℝ) :
    Summable fun n : ℕ => l ^ n • R ^ n :=
  (summable_norm_series hR l).of_norm

/-- (c) The series without its first term. -/
theorem S_sub_one (hR : ∀ n : ℕ, 1 ≤ n → ‖R ^ n‖ ≤ 1 / (n ! : ℝ)) (l : ℝ) :
    S R l - 1 = ∑' n : ℕ, l ^ (n + 1) • R ^ (n + 1) := by
  rw [S, (summable_series hR l).tsum_eq_zero_add]
  simp

/-- (c) `λRS = S - 1`, since the product with `λR` is continuous. -/
theorem mul_S (hR : ∀ n : ℕ, 1 ≤ n → ‖R ^ n‖ ≤ 1 / (n ! : ℝ)) (l : ℝ) :
    (l • R) * S R l = S R l - 1 := by
  rw [S_sub_one hR, S, ← (summable_series hR l).tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [smul_mul_smul_comm, ← pow_succ', ← pow_succ']

/-- (c) `SλR = S - 1`. -/
theorem S_mul (hR : ∀ n : ℕ, 1 ≤ n → ‖R ^ n‖ ≤ 1 / (n ! : ℝ)) (l : ℝ) :
    S R l * (l • R) = S R l - 1 := by
  rw [S_sub_one hR, S, ← (summable_series hR l).tsum_mul_right]
  refine tsum_congr fun n => ?_
  rw [smul_mul_smul_comm, ← pow_succ, ← pow_succ]

/-- (c) `(1 - λR) f = g` holds exactly for `f = Sg`. -/
theorem solve_iff (hR : ∀ n : ℕ, 1 ≤ n → ‖R ^ n‖ ≤ 1 / (n ! : ℝ)) (l : ℝ) (f g : E) :
    (1 - l • R) f = g ↔ f = S R l g := by
  have left : S R l * (1 - l • R) = 1 := by rw [mul_sub, mul_one, S_mul hR, sub_sub_cancel]
  have right : (1 - l • R) * S R l = 1 := by rw [sub_mul, one_mul, mul_S hR, sub_sub_cancel]
  constructor
  · rintro rfl
    exact (congrArg (fun Q : E →L[ℝ] E => Q f) left).symm
  · rintro rfl
    exact congrArg (fun Q : E →L[ℝ] E => Q g) right

/-- (c) The solution as a series in `E`: `Sg = ∑ λⁿRⁿg`. -/
theorem hasSum_S_apply (hR : ∀ n : ℕ, 1 ≤ n → ‖R ^ n‖ ≤ 1 / (n ! : ℝ)) (l : ℝ) (g : E) :
    HasSum (fun n : ℕ => l ^ n • (R ^ n) g) (S R l g) :=
  (ContinuousLinearMap.apply ℝ E g).hasSum (summable_series hR l).hasSum

end Series

/-- (c) The equation says `(1 - λT) f = g`. -/
theorem equation_iff (l : ℝ) (f g : V) :
    (∀ x : Icc (0 : ℝ) 1, f x = g x + l * ∫ s in (0 : ℝ)..x, ext f s) ↔ (1 - l • T) f = g := by
  rw [ContinuousMap.ext_iff]
  refine forall_congr' fun x => ?_
  change _ ↔ f x - l * (∫ s in (0 : ℝ)..x, ext f s) = g x
  exact sub_eq_iff_eq_add.symm

/-- (c) The equation holds exactly for `f = Sg`. -/
theorem equation_iff_eq (l : ℝ) (f g : V) :
    (∀ x : Icc (0 : ℝ) 1, f x = g x + l * ∫ s in (0 : ℝ)..x, ext f s) ↔ f = S T l g :=
  (equation_iff l f g).trans (solve_iff (fun _ => norm_pow_le) l f g)

/-- `x.ana.operators.volterra.solution`. The bounded linear map `T` integrates from the left end.
(a) `‖T‖ = 1`. (b) `‖Tⁿ‖ = 1/n!` for `n ≥ 1`. (c) For all `λ` and `g` the equation
`f(x) = g(x) + λ ∫₀ˣ f` has exactly one solution in `V`, the sum of the series `∑ λⁿTⁿg`. -/
theorem solution :
    (∀ (f : V) (x : Icc (0 : ℝ) 1), T f x = ∫ s in (0 : ℝ)..x, ext f s) ∧
    ‖T‖ = 1 ∧
    (∀ n : ℕ, 1 ≤ n → ‖T ^ n‖ = 1 / (n ! : ℝ)) ∧
    ∀ (l : ℝ) (g : V),
      (∃! f : V, ∀ x : Icc (0 : ℝ) 1, f x = g x + l * ∫ s in (0 : ℝ)..x, ext f s) ∧
      ∀ f : V, (∀ x : Icc (0 : ℝ) 1, f x = g x + l * ∫ s in (0 : ℝ)..x, ext f s) →
        HasSum (fun n : ℕ => l ^ n • (T ^ n) g) f := by
  refine ⟨T_apply, norm_T, fun n hn => norm_pow hn, fun l g => ⟨?_, fun f hf => ?_⟩⟩
  · exact ⟨S T l g, (equation_iff_eq l _ g).2 rfl, fun f hf => (equation_iff_eq l f g).1 hf⟩
  · rw [(equation_iff_eq l f g).1 hf]
    exact hasSum_S_apply (fun _ => norm_pow_le) l g

end Arche.Lessons.First.W5Operators.Volterra
