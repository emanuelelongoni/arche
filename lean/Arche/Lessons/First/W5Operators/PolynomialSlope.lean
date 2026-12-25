import Arche.Lessons.First.W5Operators.Continuous
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.Compact

set_option autoImplicit false

/-!
# Small functions with steep slopes

Certifies `ana.operators.false-all-continuous.witness`: on the real polynomials with the largest
absolute value on `[0,1]` as norm, the linear map `p ↦ p'(1)` is not continuous.
-/

namespace Arche.Lessons.First.W5Operators.PolynomialSlope

open Polynomial Filter Topology Set
open Arche.Lessons.First.W5Near.NormMetric (IsNorm ConvergesTo)
open Arche.Lessons.First.W5Operators.Continuous

/-- `‖p‖`, the largest `|p(x)|` for `0 ≤ x ≤ 1`. -/
noncomputable def maxNorm (p : ℝ[X]) : ℝ := sSup ((fun x => |p.eval x|) '' Icc 0 1)

/-- The supremum is a maximum, because `[0,1]` is compact. -/
theorem maxNorm_isGreatest (p : ℝ[X]) :
    IsGreatest ((fun x => |p.eval x|) '' Icc 0 1) (maxNorm p) :=
  (isCompact_Icc.image p.continuous.abs).isGreatest_sSup
    ((nonempty_Icc.2 zero_le_one).image _)

theorem le_maxNorm (p : ℝ[X]) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : |p.eval x| ≤ maxNorm p :=
  (maxNorm_isGreatest p).2 ⟨x, hx, rfl⟩

/-- This is a norm: a polynomial that is `0` on `[0,1]` has infinitely many zeros. -/
theorem maxNorm_isNorm : IsNorm ℝ maxNorm := by
  refine ⟨fun p => (abs_nonneg _).trans (le_maxNorm p (left_mem_Icc.2 zero_le_one)),
    fun p h => ?_, fun t p => ?_, fun p q => ?_⟩
  · refine p.eq_zero_of_infinite_isRoot ((Icc_infinite zero_lt_one).mono fun x hx => ?_)
    exact abs_nonpos_iff.1 (h ▸ le_maxNorm p hx)
  · obtain ⟨⟨x, hx, ex⟩, -⟩ := maxNorm_isGreatest (t • p)
    obtain ⟨⟨y, hy, ey⟩, -⟩ := maxNorm_isGreatest p
    refine le_antisymm ?_ ?_
    · rw [← ex]
      simp only [eval_smul, smul_eq_mul, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (le_maxNorm p hx) (abs_nonneg t)
    · rw [← ey, Real.norm_eq_abs, ← abs_mul]
      simpa only [eval_smul, smul_eq_mul] using le_maxNorm (t • p) hy
  · obtain ⟨⟨x, hx, ex⟩, -⟩ := maxNorm_isGreatest (p + q)
    rw [← ex]
    simp only [eval_add]
    exact (abs_add_le _ _).trans (add_le_add (le_maxNorm p hx) (le_maxNorm q hx))

/-- The linear map `T(p) = p'(1)`. -/
noncomputable def slope : ℝ[X] →ₗ[ℝ] ℝ := (leval 1).comp derivative

theorem slope_apply (p : ℝ[X]) : slope p = (derivative p).eval 1 := rfl

/-- `‖xⁿ‖ = 1`. -/
theorem maxNorm_pow (n : ℕ) : maxNorm (X ^ n) = 1 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨⟨x, hx, ex⟩, -⟩ := maxNorm_isGreatest (X ^ n)
    rw [← ex]
    simp only [eval_pow, eval_X, abs_pow, abs_of_nonneg hx.1]
    exact pow_le_one₀ hx.1 hx.2
  · simpa using le_maxNorm (X ^ n) (right_mem_Icc.2 zero_le_one)

/-- `T(xⁿ) = n`. -/
theorem slope_pow (n : ℕ) : slope (X ^ n) = n := by
  simp [slope_apply, derivative_X_pow]

/-- `T` is not bounded. -/
theorem slope_not_bounded : ¬ Bounded maxNorm (fun y => ‖y‖) slope := by
  rintro ⟨C, -, hC⟩
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have := hC (X ^ n)
  simp only [slope_pow, maxNorm_pow, mul_one, RCLike.norm_natCast] at this
  linarith

/-- The polynomials `xⁿ/√n` tend to `0`, and their images are `√n`, which grow without bound. -/
theorem direct :
    ConvergesTo maxNorm (fun n : ℕ => (1 / √(n : ℝ)) • (X ^ n : ℝ[X])) 0 ∧
    (∀ n : ℕ, slope ((1 / √(n : ℝ)) • X ^ n) = √(n : ℝ)) ∧
    Tendsto (fun n : ℕ => slope ((1 / √(n : ℝ)) • X ^ n)) atTop atTop := by
  have image : ∀ n : ℕ, slope ((1 / √(n : ℝ)) • X ^ n) = √(n : ℝ) := fun n => by
    rw [map_smul, slope_pow, smul_eq_mul, one_div_mul_eq_div, Real.div_sqrt]
  have grow : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨?_, image, by simpa only [image] using grow⟩
  have : ∀ n : ℕ, maxNorm ((1 / √(n : ℝ)) • (X ^ n : ℝ[X]) - 0) = 1 / √(n : ℝ) := fun n => by
    rw [sub_zero, maxNorm_isNorm.smul, maxNorm_pow, mul_one, Real.norm_of_nonneg (by positivity)]
  simp only [ConvergesTo, this]
  simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp grow

/-- Where the argument breaks: `1, x, x², …` is a basis, and the values at its members have no
upper bound. -/
theorem breaks : (∀ n : ℕ, basisMonomials ℝ n = X ^ n) ∧
    ¬ ∃ M : ℝ, ∀ n : ℕ, |slope (X ^ n)| ≤ M := by
  refine ⟨fun n => monomial_one_right_eq_X_pow n, ?_⟩
  rintro ⟨M, hM⟩
  obtain ⟨n, hn⟩ := exists_nat_gt M
  have := hM n
  rw [slope_pow, Nat.abs_cast] at this
  linarith

/-- `T` is not continuous, by `ana.operators.continuous`. -/
theorem slope_not_continuous :
    ¬ ContinuousFor maxNorm_isNorm slope :=
  fun h => slope_not_bounded ((continuousFor_iff_bounded maxNorm_isNorm slope).1 h)

/-- The claim of `ana.operators.false-all-continuous` is false. -/
theorem claim_false :
    ¬ ∀ (V W : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
      [NormedSpace ℝ W] (T : V →ₗ[ℝ] W), Continuous T := by
  intro claim
  let := normedGroup maxNorm_isNorm
  let := normedSpace maxNorm_isNorm
  exact slope_not_continuous (claim ℝ[X] ℝ slope)

/-- Certifies `ana.operators.false-all-continuous.witness`. -/
theorem polynomialSlope :
    IsNorm ℝ maxNorm ∧ (∀ p, IsGreatest ((fun x => |p.eval x|) '' Icc 0 1) (maxNorm p)) ∧
    (∀ p, slope p = (derivative p).eval 1) ∧
    (∀ n : ℕ, maxNorm (X ^ n) = 1 ∧ slope (X ^ n) = n) ∧
    ¬ Bounded maxNorm (fun y => ‖y‖) slope ∧
    ¬ ContinuousFor maxNorm_isNorm slope ∧
    (ConvergesTo maxNorm (fun n : ℕ => (1 / √(n : ℝ)) • (X ^ n : ℝ[X])) 0 ∧
      (∀ n : ℕ, slope ((1 / √(n : ℝ)) • X ^ n) = √(n : ℝ)) ∧
      Tendsto (fun n : ℕ => slope ((1 / √(n : ℝ)) • X ^ n)) atTop atTop) ∧
    ((∀ n : ℕ, basisMonomials ℝ n = X ^ n) ∧ ¬ ∃ M : ℝ, ∀ n : ℕ, |slope (X ^ n)| ≤ M) ∧
    ¬ ∀ (V W : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
      [NormedSpace ℝ W] (T : V →ₗ[ℝ] W), Continuous T :=
  ⟨maxNorm_isNorm, maxNorm_isGreatest, slope_apply, fun n => ⟨maxNorm_pow n, slope_pow n⟩,
    slope_not_bounded, slope_not_continuous, direct, breaks, claim_false⟩

end Arche.Lessons.First.W5Operators.PolynomialSlope
