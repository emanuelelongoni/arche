import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Arche.Developments.RepeatingAStep.Claim1

open Filter Topology

/-!
Certificate for the claim `m1` of `dev.ana.contract.banach.repeating-a-step`, stated in the opening
and in the section "Two walkers".

`T^[n] x` is the place of the walk from `x` after `n` steps. Both walks have a closed form: the
distance from 2 is halved by each step of `T` and doubled by each step of `S`.
-/

/-- Halve and add 1. -/
noncomputable def T (x : ℝ) : ℝ := x / 2 + 1

/-- Double and subtract 2. -/
def S (x : ℝ) : ℝ := 2 * x - 2

theorem iterate_T (x : ℝ) (n : ℕ) : T^[n] x = 2 + (x - 2) * (1 / 2) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, T, pow_succ]; ring

theorem iterate_S (x : ℝ) (n : ℕ) : S^[n] x = 2 + (x - 2) * 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, S, pow_succ]; ring

/-- The claim `m1`. -/
theorem certificate :
    -- each has 2 as its only fixed point
    (∀ x : ℝ, T x = x ↔ x = 2) ∧
    (∀ x : ℝ, S x = x ↔ x = 2) ∧
    -- `T` halves every distance and `S` doubles it
    (∀ x y : ℝ, |T x - T y| = |x - y| / 2) ∧
    (∀ x y : ℝ, |S x - S y| = 2 * |x - y|) ∧
    -- every walk of `T` converges to 2
    (∀ x : ℝ, Tendsto (fun n : ℕ => T^[n] x) atTop (𝓝 2)) ∧
    -- every walk of `S` that does not start at 2 is unbounded
    (∀ x : ℝ, x ≠ 2 → ¬ Bornology.IsBounded (Set.range fun n : ℕ => S^[n] x)) := by
  refine ⟨fun x => ?_, fun x => ?_, fun x y => ?_, fun x y => ?_, fun x => ?_, fun x hx hb => ?_⟩
  · unfold T
    constructor <;> intro h <;> linarith
  · unfold S
    constructor <;> intro h <;> linarith
  · have e : T x - T y = (x - y) / 2 := by unfold T; ring
    rw [e, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
  · have e : S x - S y = 2 * (x - y) := by unfold S; ring
    rw [e, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
  · have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)).const_mul (x - 2)).const_add 2
    simpa only [iterate_T, mul_zero, add_zero] using h
  · obtain ⟨C, hC⟩ := hb.exists_norm_le
    have pos : 0 < |x - 2| := abs_pos.2 (sub_ne_zero.2 hx)
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((C + 2) / |x - 2|) (one_lt_two : (1 : ℝ) < 2)
    have h := hC _ ⟨n, rfl⟩
    simp only [iterate_S, Real.norm_eq_abs] at h
    rw [div_lt_iff₀ pos] at hn
    have e : |(x - 2) * 2 ^ n| = 2 ^ n * |x - 2| := by
      rw [abs_mul, abs_of_pos (pow_pos two_pos n : (0 : ℝ) < 2 ^ n), mul_comm]
    have t := abs_sub_abs_le_abs_sub ((x - 2) * 2 ^ n) (-2)
    rw [e, abs_neg, abs_of_pos (two_pos : (0 : ℝ) < 2), sub_neg_eq_add,
      add_comm ((x - 2) * 2 ^ n)] at t
    linarith

end Arche.Developments.RepeatingAStep.Claim1
