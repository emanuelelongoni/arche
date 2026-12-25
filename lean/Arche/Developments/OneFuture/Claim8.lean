import Arche.Developments.OneFuture.Basic

set_option autoImplicit false

namespace Arche.Developments.OneFuture.Claim8

/-!
Certificate for the claim `m8` of `dev.ana.contract.picard.one-future`, stated in
the section "How far do two films part?".
-/

open Set Filter Topology Function
open Arche.Lessons.Contractions

/-- The bound after `k` more insertions: `A (1 + Lt + ... + (Lt)^k/k!) + (Lt)^(k+1)/(k+1)! U`. -/
noncomputable def bound (A L U : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  A * ∑ i ∈ Finset.range (k + 1), (L * t) ^ i / i.factorial +
    (L * t) ^ (k + 1) / (k + 1).factorial * U

/-- The bound, put into the right side, gives the next bound. -/
theorem insert (A L U t : ℝ) (k : ℕ) :
    A + L * ∫ s in (0 : ℝ)..t, bound A L U k s = bound A L U (k + 1) t := by
  have e : ∀ s, L * bound A L U k s =
      (∑ i ∈ Finset.range (k + 1), L * ((L * (s - 0)) ^ i / i.factorial * A)) +
        L * ((L * (s - 0)) ^ (k + 1) / (k + 1).factorial * U) := fun s => by
    rw [bound, mul_add, Finset.mul_sum, Finset.mul_sum, sub_zero]
    exact congrArg (· + _) (Finset.sum_congr rfl fun i _ => by ring)
  rw [← intervalIntegral.integral_const_mul]
  simp only [e]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_finsetSum
      fun i _ => Continuous.intervalIntegrable (by fun_prop) _ _]
  simp only [Picard.integratePower]
  simp only [sub_zero]
  rw [bound, Finset.sum_range_succ' _ (k + 1), mul_add, Finset.mul_sum, ← add_assoc]
  simp only [mul_comm A, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
  ring

theorem bounds {u : ℝ → ℝ} {T A L U : ℝ} (hu : ContinuousOn u (Icc 0 T)) (hL : 0 ≤ L)
    (H : ∀ t ∈ Icc 0 T, u t ≤ A + L * ∫ s in (0 : ℝ)..t, u s) (hU : ∀ t ∈ Icc 0 T, u t ≤ U)
    (k : ℕ) : ∀ t ∈ Icc 0 T, u t ≤ bound A L U k t := by
  have next {g : ℝ → ℝ} (cg : Continuous g) (h : ∀ t ∈ Icc 0 T, u t ≤ g t) :
      ∀ t ∈ Icc 0 T, u t ≤ A + L * ∫ s in (0 : ℝ)..t, g s := fun t ht => by
    refine (H t ht).trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ hL) A)
    exact intervalIntegral.integral_mono_on ht.1 (Gronwall.integ hu ht)
      (cg.intervalIntegrable _ _) fun s hs => h s ⟨hs.1, hs.2.trans ht.2⟩
  induction k with
  | zero =>
    intro t ht
    have := next (g := fun _ => U) continuous_const hU t ht
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at this
    simpa [bound, mul_assoc] using this
  | succ k ih =>
    intro t ht
    rw [← insert]
    exact next (by unfold bound; fun_prop) ih t ht

/-- The claim `m8`. The bound `U` exists because `u` is continuous, and need not be `≥ 0`. -/
theorem certificate (T : ℝ) (u : ℝ → ℝ) (hu : ContinuousOn u (Icc 0 T)) (A L : ℝ) (hL : 0 ≤ L)
    (H : ∀ t ∈ Icc 0 T, u t ≤ A + L * ∫ s in (0 : ℝ)..t, u s) :
    -- the bounds one after the other
    (∀ U : ℝ, (∀ t ∈ Icc 0 T, u t ≤ U) → ∀ (k : ℕ), ∀ t ∈ Icc 0 T,
      u t ≤ A * ∑ i ∈ Finset.range (k + 1), (L * t) ^ i / i.factorial +
        (L * t) ^ (k + 1) / (k + 1).factorial * U) ∧
    -- what remains
    ∀ t ∈ Icc 0 T, u t ≤ A * Real.exp (L * t) := by
  refine ⟨fun U hU => bounds hu hL H hU, fun t ht => ?_⟩
  obtain ⟨U, hU⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  have series : Tendsto (fun k : ℕ => ∑ i ∈ Finset.range (k + 1), (L * t) ^ i / i.factorial) atTop
      (𝓝 (Real.exp (L * t))) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (L * t)).tendsto_sum_nat.comp
      (tendsto_add_atTop_nat 1)
  have last : Tendsto (fun k : ℕ => (L * t) ^ (k + 1) / (k + 1).factorial) atTop (𝓝 0) :=
    (FloorSemiring.tendsto_pow_div_factorial_atTop (L * t)).comp (tendsto_add_atTop_nat 1)
  have lim := (series.const_mul A).add (last.mul_const U)
  rw [zero_mul, add_zero] at lim
  exact ge_of_tendsto' lim fun k =>
    bounds hu hL H (fun s hs => (le_abs_self _).trans (hU s hs)) k t ht

end Arche.Developments.OneFuture.Claim8
