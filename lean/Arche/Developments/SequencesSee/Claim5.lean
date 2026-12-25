import Arche.Developments.SequencesSee.Claim1
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.Algebra.Polynomial

set_option autoImplicit false

namespace Arche.Developments.SequencesSee.Claim5

/-!
Certificate for the claim `m5` of `dev.top.filters.first-countable.a-lamp-for-every-number`, stated
in the problem "Limits of limits". The set of all functions `ℝ → ℝ` carries Mathlib's product
topology. That no single sequence of continuous functions converges to `g` is quoted in the text
without a proof and is not part of the claim.
-/

open Set Topology Filter
open Arche.Lessons.First.W4Topology.Products (ConvergesTo convergesTo_iff)
open scoped Nat

/-- Convergence by open sets is Mathlib's convergence. -/
theorem converges_iff_tendsto {X : Type*} [TopologicalSpace X] (a : ℕ → X) (x : X) :
    ConvergesTo a x ↔ Tendsto a atTop (𝓝 x) := by
  rw [tendsto_nhds]
  refine forall_congr' fun U => forall_congr' fun _ => forall_congr' fun _ => ?_
  rw [mem_atTop_sets]
  rfl

/-- The continuous functions. -/
def C : Set (ℝ → ℝ) := {f | Continuous f}

/-- A polynomial has given values at finitely many places. -/
theorem interpolate (f : ℝ → ℝ) (s : Finset ℝ) : ∃ h ∈ C, ∀ t ∈ s, h t = f t := by
  classical
  refine ⟨fun t => (Lagrange.interpolate s id f).eval t, Polynomial.continuous _, fun t ht => ?_⟩
  exact Lagrange.eval_interpolate_at_node f (Set.injOn_id _) ht

theorem closure_C : closure C = univ := by
  refine eq_univ_of_forall fun f => mem_closure_iff.2 fun U hU hf => ?_
  obtain ⟨s, v, hv, hs⟩ := isOpen_pi_iff.1 hU f hf
  obtain ⟨h, hC, hh⟩ := interpolate f s
  exact ⟨h, hs fun t ht => by rw [hh t ht]; exact (hv t ht).2, hC⟩

open Classical in
/-- `g m t` is 1 if `m! t` is an integer, and 0 if not. -/
noncomputable def gm (m : ℕ) (t : ℝ) : ℝ := if ∃ k : ℤ, (m ! : ℝ) * t = k then 1 else 0

open Classical in
/-- `g t` is 1 if `t` is rational, and 0 if not. -/
noncomputable def g (t : ℝ) : ℝ := if ∃ q : ℚ, (q : ℝ) = t then 1 else 0

/-- `cos (x π)` is 1 or -1 if `x` is an integer; otherwise its absolute value is less than 1. -/
theorem cos_values (x : ℝ) :
    ((∃ k : ℤ, x = k) → Real.cos (x * Real.pi) = 1 ∨ Real.cos (x * Real.pi) = -1) ∧
    ((¬ ∃ k : ℤ, x = k) → |Real.cos (x * Real.pi)| < 1) := by
  constructor
  · rintro ⟨k, rfl⟩
    have := Real.sin_sq_add_cos_sq (k * Real.pi)
    rw [Real.sin_int_mul_pi] at this
    exact sq_eq_one_iff.1 (by linarith)
  · intro h
    have h0 : Real.sin (x * Real.pi) ≠ 0 := fun h0 => by
      obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 h0
      exact h ⟨k, (mul_right_cancel₀ Real.pi_ne_zero hk).symm⟩
    rw [← sq_lt_one_iff_abs_lt_one]
    have := Real.sin_sq_add_cos_sq (x * Real.pi)
    have := pow_pos (abs_pos.2 h0) 2
    rw [sq_abs] at this
    linarith

theorem tendsto_gm (m : ℕ) (t : ℝ) :
    Tendsto (fun n : ℕ => Real.cos (m ! * Real.pi * t) ^ (2 * n)) atTop (𝓝 (gm m t)) := by
  have e : (m ! : ℝ) * Real.pi * t = m ! * t * Real.pi := by ring
  simp only [e, pow_mul]
  unfold gm
  split_ifs with h
  · have : Real.cos (m ! * t * Real.pi) ^ 2 = 1 := by
      rcases (cos_values _).1 h with h | h <;> rw [h] <;> norm_num
    simp [this]
  · exact tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _)
      ((sq_lt_one_iff_abs_lt_one _).2 ((cos_values _).2 h))

theorem eventually_g (t : ℝ) : ∃ N, ∀ m ≥ N, gm m t = g t := by
  by_cases h : ∃ q : ℚ, (q : ℝ) = t
  · obtain ⟨q, rfl⟩ := h
    refine ⟨q.den, fun m hm => ?_⟩
    have h1 : ∃ k : ℤ, (m ! : ℝ) * (q : ℝ) = k := by
      obtain ⟨c, hc⟩ := Nat.dvd_factorial q.den_pos hm
      refine ⟨c * q.num, ?_⟩
      have : (q.den : ℝ) * q = q.num := by exact_mod_cast Rat.den_mul_eq_num q
      rw [hc]
      push_cast
      rw [← this]
      ring
    simp [gm, g, h1]
  · refine ⟨0, fun m _ => ?_⟩
    have h1 : ¬ ∃ k : ℤ, (m ! : ℝ) * t = k := by
      rintro ⟨k, hk⟩
      refine h ⟨k / m !, ?_⟩
      have : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
      push_cast
      rw [← hk]
      field_simp
    simp [gm, g, h, h1]

/-- The claim `m5`. -/
theorem certificate :
    -- the closure of the continuous functions is everything, by interpolation
    (∀ (f : ℝ → ℝ) (s : Finset ℝ), ∃ h ∈ C, ∀ t ∈ s, h t = f t) ∧
    closure C = univ ∧
    -- the limits of the numbers, for each `m` and `t`
    (∀ (m : ℕ) (t : ℝ),
      Tendsto (fun n : ℕ => Real.cos (m ! * Real.pi * t) ^ (2 * n)) atTop (𝓝 (gm m t))) ∧
    (∀ t : ℝ, Tendsto (fun m => gm m t) atTop (𝓝 (g t))) ∧
    -- the values of the limits
    (∀ (m : ℕ) (t : ℝ), ((∃ k : ℤ, (m ! : ℝ) * t = k) → gm m t = 1) ∧
      ((¬ ∃ k : ℤ, (m ! : ℝ) * t = k) → gm m t = 0)) ∧
    (∀ t : ℝ, ((∃ q : ℚ, (q : ℝ) = t) → g t = 1) ∧ ((¬ ∃ q : ℚ, (q : ℝ) = t) → g t = 0)) ∧
    -- the same in the space of functions: two steps lead from the continuous functions to `g`
    (∀ m n : ℕ, (fun t => Real.cos (m ! * Real.pi * t) ^ (2 * n)) ∈ C) ∧
    (∀ m : ℕ, ConvergesTo (fun (n : ℕ) (t : ℝ) => Real.cos (m ! * Real.pi * t) ^ (2 * n)) (gm m)) ∧
    ConvergesTo gm g := by
  have hg (t : ℝ) : Tendsto (fun m => gm m t) atTop (𝓝 (g t)) := by
    obtain ⟨N, hN⟩ := eventually_g t
    exact tendsto_atTop_of_eventually_const hN
  refine ⟨interpolate, closure_C, tendsto_gm, hg,
    fun m t => ⟨fun h => by simp only [gm, h, ite_true], fun h => by simp only [gm, h, ite_false]⟩,
    fun t => ⟨fun h => by simp only [g, h, ite_true], fun h => by simp only [g, h, ite_false]⟩,
    fun m n => ?_, fun m => (convergesTo_iff _ _).2 fun t =>
      (converges_iff_tendsto _ _).2 (tendsto_gm m t),
    (convergesTo_iff _ _).2 fun t => (converges_iff_tendsto _ _).2 (hg t)⟩
  change Continuous _
  fun_prop

end Arche.Developments.SequencesSee.Claim5
