import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevTopFiltersExtendSettlingDown1.Power

open Filter

/-- Weighted factorials, starting with 1 * 1!. -/
def weighted (n : ℕ) : ℕ := ∑ i ∈ Finset.range n, (i+1) * (i+1).factorial

theorem telescope (n : ℕ) : weighted n + 1 = (n+1).factorial := by
  induction n with
  | zero => simp [weighted]
  | succ n ih =>
    have step : weighted (n+1) = weighted n + (n+1) * (n+1).factorial := by
      simp only [weighted, Finset.sum_range_succ]
    rw [step, Nat.factorial_succ (n+1)]
    calc
      _ = (n+1) * (n+1).factorial + (weighted n + 1) := by ring
      _ = _ := by rw [ih]; ring

theorem residues (k : ℕ) (hk : 0 < k) :
    ∀ᶠ n : ℕ in atTop, (k : ℤ) ∣ (weighted n : ℤ) - (-1) := by
  filter_upwards [eventually_ge_atTop k] with n hn
  rw [sub_neg_eq_add]
  have h : k ∣ weighted n + 1 := by
    rw [telescope]
    exact Nat.dvd_factorial hk (by omega)
  exact_mod_cast h

theorem counting (k : ℕ) (hk : 2 ≤ k) :
    ¬ ∃ a : ℕ, ∀ᶠ n : ℕ in atTop, n ≡ a [MOD k] := by
  rintro ⟨a, h⟩
  obtain ⟨n, hn⟩ := eventually_atTop.mp h
  have h1 := (hn n le_rfl).trans (hn (n+1) (by omega)).symm
  rw [Nat.modEq_iff_dvd' (by omega), Nat.add_sub_cancel_left, Nat.dvd_one] at h1
  omega

theorem powers (k : ℕ) (hk : 0 < k) :
    (∃ a : ℕ, ∀ᶠ n : ℕ in atTop, 2^n ≡ a [MOD k]) ↔ ∃ m : ℕ, k = 2^m := by
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 ha
    have he := (hN N le_rfl).trans (hN (N+1) (Nat.le_succ N)).symm
    rw [pow_succ, Nat.modEq_iff_dvd' (by omega), show 2^N * 2 - 2^N = 2^N by omega] at he
    obtain ⟨m, _, hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp he
    exact ⟨m, hm⟩
  · rintro ⟨m, rfl⟩
    refine ⟨0, ?_⟩
    filter_upwards [eventually_ge_atTop m] with n hn
    exact Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 hn)

theorem certificate :
    (∀ n : ℕ, 1 ≤ n → weighted n = (n+1).factorial - 1) ∧
    (∀ k : ℕ, 0 < k → ∀ᶠ n : ℕ in atTop, (k : ℤ) ∣ (weighted n : ℤ) - (-1)) ∧
    (∀ k : ℕ, 2 ≤ k → ¬ ∃ a : ℕ, ∀ᶠ n : ℕ in atTop, n ≡ a [MOD k]) ∧
    (∀ k : ℕ, 0 < k → ((∃ a : ℕ, ∀ᶠ n : ℕ in atTop, 2^n ≡ a [MOD k]) ↔
      ∃ m : ℕ, k = 2^m)) := by
  refine ⟨fun n _ => ?_, residues, counting, powers⟩
  rw [← telescope, Nat.add_sub_cancel]

end Arche.Lessons.Astra.ClaimsDevTopFiltersExtendSettlingDown1.Power
