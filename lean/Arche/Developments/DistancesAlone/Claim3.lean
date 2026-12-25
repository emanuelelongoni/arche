import Arche.Developments.DistancesAlone.Basic

set_option autoImplicit false

namespace Arche.Developments.DistancesAlone.Claim3

/-!
Certificate for the claim `m3` of `dev.ana.near.limits.distances-alone`, stated in
the section "To settle, and to arrive".
-/

open Filter Topology
open Arche.Lessons.First.W5Near.PowersOfTwo Arche.Lessons.First.W5Near.SameLimits

/-- The distance of two rational numbers by the 2-adic absolute value. -/
noncomputable def dQ (x y : ℚ) : ℝ := ((padicNorm 2 (x - y) : ℚ) : ℝ)

/-- Multiplying by 3 and adding 1 keeps limits. -/
theorem three_lim {x : ℕ → ℤ} {t : ℤ} (h : Lim d x t) :
    Lim d (fun n => 3 * x n + 1) (3 * t + 1) := by
  rw [lim_d_iff] at *
  intro k
  obtain ⟨N, hN⟩ := h k
  refine ⟨N, fun n hn => ?_⟩
  have e : 3 * x n + 1 - (3 * t + 1) = 3 * (x n - t) := by ring
  rw [e]
  exact (hN n hn).mul_left 3

/-- For the usual distance a Cauchy sequence of integers stands still from some place on. -/
theorem stands_still {x : ℕ → ℤ} (h : IsCauchy usual x) : ∃ N, ∀ n ≥ N, x n = x N := by
  obtain ⟨N, hN⟩ := h 1 one_pos
  exact ⟨N, fun n hn => usual_lt_one.1 (hN n hn N le_rfl)⟩

/-- A fraction with an odd denominator has the size of its numerator. -/
theorem size_fraction (a b : ℤ) (hb : Odd b) :
    ((padicNorm 2 ((a : ℚ) / b) : ℚ) : ℝ) = size a := by
  have h : size b = 1 := by
    have := size_eq (n := b) (k := 0) (by simp) (by
      rw [zero_add, pow_one, ← even_iff_two_dvd, Int.not_even_iff_odd]
      exact hb)
    simpa using this
  rw [padicNorm.div, Rat.cast_div, padicNorm_eq, padicNorm_eq, h, div_one]

/-- The claim `m3`. Here `s n = 1 + 4 + ⋯ + 4^{n-1}`. -/
theorem certificate :
    -- the sums `1, 5, 21, 85`
    ((∀ n, s n = ∑ i ∈ Finset.range n, (4 : ℤ) ^ i) ∧ s 1 = 1 ∧ s 2 = 5 ∧ s 3 = 21 ∧ s 4 = 85) ∧
    -- they settle for the halving distance
    ((∀ N m n : ℕ, N ≤ m → N ≤ n → (4 : ℤ) ^ N ∣ s m - s n) ∧ IsCauchy d s) ∧
    -- `3 s_n + 1 = 4^n → 0`
    ((∀ n, 3 * s n + 1 = 4 ^ n) ∧ Lim d (fun n => 3 * s n + 1) 0) ∧
    -- a limit `t` would satisfy `3t + 1 = 0`, which no integer does
    ((∀ (x : ℕ → ℤ) (t : ℤ), Lim d x t → Lim d (fun n => 3 * x n + 1) (3 * t + 1)) ∧
      (∀ t : ℤ, Lim d s t → 3 * t + 1 = 0) ∧ (∀ t : ℤ, 3 * t + 1 ≠ 0) ∧ ∀ t : ℤ, ¬ Lim d s t) ∧
    -- the integers with the halving distance are not complete
    ¬ Complete d ∧
    -- with the usual distance Cauchy sequences stand still, and the integers are complete
    ((∀ m n : ℤ, usual m n < 1 → m = n) ∧
      (∀ x : ℕ → ℤ, IsCauchy usual x → ∃ N, ∀ n ≥ N, x n = x N) ∧ Complete usual) ∧
    -- among the fractions, with a distance that extends the halving distance, the sums tend to -1/3
    (IsDistance dQ ∧ (∀ m n : ℤ, dQ m n = d m n) ∧
      (∀ a b : ℤ, Odd b → dQ ((a : ℚ) / b) 0 = d a 0) ∧
      (∀ n, (s n : ℚ) - (-1 / 3) = 4 ^ n / 3) ∧ (∀ n, dQ (s n) (-1 / 3) = d (4 ^ n) 0) ∧
      Lim dQ (fun n => (s n : ℚ)) (-1 / 3)) := by
  have three (n : ℕ) : 3 * s n + 1 = 4 ^ n := by rw [three_s]; ring
  have zero : Lim d (fun n => 3 * s n + 1) 0 := by
    simpa only [Lim, three, d, sub_zero, size_four_pow] using inv_pow_lim (b := 4) (by norm_num)
  have solve (t : ℤ) (h : Lim d s t) : 3 * t + 1 = 0 := by
    have h3 := three_lim h
    rw [← d_eq_zero]
    refine le_antisymm ?_ (size_nonneg _)
    have sum := h3.add zero
    rw [add_zero] at sum
    refine ge_of_tendsto' sum fun n => ?_
    have := d_triangle (3 * t + 1) (3 * s n + 1) 0
    rwa [d_symm (3 * t + 1) (3 * s n + 1)] at this
  have none (t : ℤ) : 3 * t + 1 ≠ 0 := by omega
  refine ⟨⟨fun _ => rfl, by decide, by decide, by decide, by decide⟩, ⟨fun N m n hm hn => ?_,
    s_cauchy⟩, ⟨three, zero⟩, ⟨fun _ _ => three_lim, solve, none, fun t h => none t (solve t h)⟩,
    fun h => ?_, ⟨fun _ _ => usual_lt_one.1, fun _ => stands_still, fun x hx => ?_⟩,
    ⟨⟨fun x y => ?_, fun x y => ?_, fun x y => ?_, fun x y z => ?_⟩, fun m n => ?_,
      fun a b hb => ?_, fun n => ?_, fun n => ?_, ?_⟩⟩
  · have := dvd_sub (s_dvd hm) (s_dvd hn)
    rwa [sub_sub_sub_cancel_right] at this
  · obtain ⟨t, ht⟩ := h s s_cauchy
    exact none t (solve t ht)
  · obtain ⟨N, hN⟩ := stands_still hx
    refine ⟨x N, (lim_iff isDistance_usual).2 fun r hr => ⟨N, fun n hn => ?_⟩⟩
    change usual (x n) (x N) < r
    rw [hN n hn, (isDistance_usual.zero_iff _ _).2 rfl]
    exact hr
  · unfold dQ
    exact_mod_cast padicNorm.nonneg _
  · unfold dQ
    rw [Rat.cast_eq_zero]
    refine ⟨fun h => sub_eq_zero.1 (padicNorm.zero_of_padicNorm_eq_zero h), fun h => ?_⟩
    simp [h]
  · unfold dQ
    rw [← padicNorm.neg, neg_sub]
  · unfold dQ
    have := padicNorm.triangle_ineq (p := 2) (x - y) (y - z)
    rw [sub_add_sub_cancel] at this
    exact_mod_cast this
  · unfold dQ
    rw [← Int.cast_sub, padicNorm_eq]
    rfl
  · unfold dQ
    rw [sub_zero, size_fraction a b hb, d, sub_zero]
  · have h : (3 : ℚ) * s n + 1 = 4 ^ n := by exact_mod_cast three n
    linarith
  · rw [d, sub_zero, size_four_pow]
    exact s_third n
  · simpa only [Lim, dQ, s_third] using inv_pow_lim (b := 4) (by norm_num)

end Arche.Developments.DistancesAlone.Claim3
