import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaLaplaceImpulseBalloonInAChurch1.Echo
open PowerSeries
noncomputable section

def geometric (c : ℝ) : PowerSeries ℝ := PowerSeries.mk fun n => (-c)^n
def noise : PowerSeries ℝ := PowerSeries.mk fun n => (-1:ℝ)^n / 1000

lemma undo (c : ℝ) :
    (1 + C c * X) * geometric c = 1 := by
  rw [add_mul, one_mul, mul_assoc]
  apply PowerSeries.ext
  intro n
  rw [map_add, coeff_C_mul, coeff_one]
  cases n with
  | zero => rw [coeff_zero_X_mul, geometric, coeff_mk]; norm_num
  | succ n =>
    rw [coeff_succ_X_mul, geometric, coeff_mk, coeff_mk, pow_succ, ite_eq_right (Nat.succ_ne_zero _)]
    ring

lemma accumulated (m : ℕ) :
    coeff m (geometric 1 * noise) = (m + 1 : ℝ) * ((-1:ℝ)^m / 1000) := by
  rw [coeff_mul]
  calc
    _ = ∑ _p ∈ Finset.HasAntidiagonal.antidiagonal m, ((-1:ℝ)^m / 1000) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [geometric, noise, coeff_mk, coeff_mk, ← mul_div_assoc, ← pow_add,
        Finset.HasAntidiagonal.mem_antidiagonal.mp hp]
    _ = _ := by rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul, Nat.cast_add,
        Nat.cast_one]

theorem certificate (d : ℕ) (hd : 1 ≤ d) :
    ∃ invEcho : ℝ → PowerSeries ℝ,
      (∀ b : ℝ, (1 + C b * X^d) * invEcho b = 1 ∧
        (∀ j : ℕ, coeff (d*j) (invEcho b) = (-b)^j) ∧
        ∀ n : ℕ, ¬ d ∣ n → coeff n (invEcho b) = 0) ∧
      ∀ e : PowerSeries ℝ,
        (∀ j : ℕ, coeff (j*d) e = (-1:ℝ)^j / 1000) →
        (∀ n : ℕ, ¬ d ∣ n → coeff n e = 0) →
        ∀ m : ℕ, |coeff (m*d) (invEcho 1 * e)| = (m+1 : ℝ) / 1000 := by
  have h : d ≠ 0 := by omega
  have hu (b : ℝ) : (1 + C b * X^d) * expand d h (geometric b) = 1 := by
    simpa only [map_mul, map_add, map_one, expand_C, expand_X] using
      congrArg (expand d h) (undo b)
  refine ⟨fun b => expand d h (geometric b),
    fun b => ⟨hu b, fun j => ?_, fun n hn => coeff_expand_of_not_dvd d h _ hn⟩, ?_⟩
  · rw [coeff_expand_mul, geometric, coeff_mk]
  · intro e he hz m
    have eq : e = expand d h noise := by
      apply PowerSeries.ext
      intro n
      by_cases hn : d ∣ n
      · obtain ⟨j,rfl⟩ := hn
        rw [coeff_expand_mul, noise, coeff_mk, Nat.mul_comm d j, he]
      · rw [hz n hn, coeff_expand_of_not_dvd d h _ hn]
    rw [eq, ← map_mul, Nat.mul_comm m d, coeff_expand_mul, accumulated,
      abs_mul, abs_div, abs_pow]
    simp [abs_of_nonneg (show (0:ℝ) ≤ m + 1 by positivity)]
    ring

end
end Arche.Lessons.Astra.ClaimsDevAnaLaplaceImpulseBalloonInAChurch1.Echo
