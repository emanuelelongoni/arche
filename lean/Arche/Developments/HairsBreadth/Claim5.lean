import Arche.Developments.HairsBreadth.Basic
import Arche.Lessons.First.W5Operators.PolynomialSlope

set_option autoImplicit false

namespace Arche.Developments.HairsBreadth.Claim5

/-!
Certificate for the claim `m5` of `dev.ana.operators.bounded.hairs-breadth`, stated in the exercise
"Any value at almost no cost". The length of a polynomial is the largest `|p(x)|` for `0 ≤ x ≤ 1`.
-/

open Polynomial Set
open Arche.Lessons.First.W5Near.NormMetric (IsNorm)
open Arche.Lessons.First.W5Operators.PolynomialSlope

/-- The map `p ↦ (x p)'`. -/
noncomputable def T : ℝ[X] →ₗ[ℝ] ℝ[X] where
  toFun p := derivative (X * p)
  map_add' p q := by rw [mul_add, derivative_add]
  map_smul' t p := by rw [mul_smul_comm, derivative_smul, RingHom.id_apply]

theorem T_pow (n : ℕ) : T (X ^ n) = ((n : ℝ) + 1) • X ^ n := by
  change derivative (X * X ^ n) = _
  rw [← pow_succ', derivative_X_pow, smul_eq_C_mul]
  simp

/-- The claim `m5`. -/
theorem certificate :
    -- every value is taken as close as one likes to every point
    (∀ (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (f : V →ₗ[ℝ] ℝ),
      (¬ ∃ C : ℝ, ∀ x, |f x| ≤ C * ‖x‖) →
      ∀ (c : ℝ) (x : V), ∀ r > 0, ∃ z, f z = c ∧ ‖z - x‖ < r) ∧
    -- the length of a polynomial is a norm, and is reached
    (IsNorm ℝ maxNorm ∧
      ∀ p : ℝ[X], IsGreatest ((fun x => |p.eval x|) '' Icc 0 1) (maxNorm p)) ∧
    -- the map `T` is linear, and what it does with the powers of `x`
    ((∀ p, T p = derivative (X * p)) ∧
      (∀ p q, T (p + q) = T p + T q) ∧ (∀ (t : ℝ) p, T (t • p) = t • T p) ∧
      ∀ n : ℕ, T (X ^ n) = ((n : ℝ) + 1) • X ^ n) ∧
    -- it has no factor
    (¬ ∃ C : ℝ, ∀ p, maxNorm (T p) ≤ C * maxNorm p) ∧
    -- and only `0` goes to `0`
    (∀ p, T p = 0 ↔ p = 0) := by
  refine ⟨fun V _ _ f hf c x r hr => ?_, ⟨maxNorm_isNorm, maxNorm_isGreatest⟩,
    ⟨fun _ => rfl, map_add T, map_smul T, T_pow⟩, ?_, fun p => ⟨fun h => ?_, ?_⟩⟩
  · -- the vector `x + (c - f(x)) y` with a short `y` of the value 1
    obtain ⟨n, hn⟩ := exists_nat_gt (|c - f x| / r)
    have pos : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
    obtain ⟨y, hy, e⟩ := short_vectors_one hf (n := n) (by exact_mod_cast pos)
    refine ⟨x + (c - f x) • y, by simp [e], ?_⟩
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    calc |c - f x| * ‖y‖ ≤ |c - f x| * (1 / n) := by gcongr
      _ < r := by
        rw [mul_one_div, div_lt_iff₀ pos]
        rw [div_lt_iff₀ hr] at hn
        linarith
  · rintro ⟨C, hC⟩
    obtain ⟨n, hn⟩ := exists_nat_gt C
    have := hC (X ^ n)
    rw [T_pow, maxNorm_isNorm.smul, maxNorm_pow, Real.norm_of_nonneg (by positivity)] at this
    linarith
  · -- `x p` has the slope 0, so it is constant, and at 0 it is 0
    have h1 : X * p = C ((X * p).coeff 0) := eq_C_of_derivative_eq_zero h
    rw [mul_coeff_zero, coeff_X_zero, zero_mul, C_0] at h1
    exact (mul_eq_zero.1 h1).resolve_left X_ne_zero
  · rintro rfl
    exact map_zero T

end Arche.Developments.HairsBreadth.Claim5
