import Mathlib

open Real

namespace Arche.Lessons.Astra.ClaimsDevNtClassOneNineFivePlaces2.Numbers

def Works (m n : ℕ) : Prop :=
  ∀ (K : Type) [Field K], ∀ w s t : K, t ≠ 0 → w^3 = t → s^5 = t → (w^m/s^n)^15 = t

private theorem calculate {K : Type} [Field K] (m n : ℕ) (w s t : K)
    (ht : t ≠ 0) (hw : w^3 = t) (hs : s^5 = t) :
    (w^m/s^n)^15 = t^(5*(m : ℤ)-3*(n : ℤ)) := by
  have hw' : w^15 = t^5 := by rw [← hw, ← pow_mul]
  have hs' : s^15 = t^3 := by rw [← hs, ← pow_mul]
  have hw'' : (w^m)^15 = (w^15)^m := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  have hs'' : (s^n)^15 = (s^15)^n := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  rw [div_pow, hw'', hs'', hw', hs', zpow_sub₀ ht, zpow_mul, zpow_mul]
  norm_num

theorem fifteenth_power :
    (∀ m n, Works m n ↔ 5*(m : ℤ)-3*(n : ℤ) = 1) ∧
    Works 2 3 ∧ (∀ m n : ℕ, 0 < m → 0 < n → Works m n → 2 ≤ m ∧ 3 ≤ n) := by
  have he (m n : ℕ) : Works m n ↔ 5*(m : ℤ)-3*(n : ℤ) = 1 := by
    constructor
    · intro h
      have hw : ((2 : ℚ)^5)^3 = (2 : ℚ)^15 := by norm_num
      have hs : ((2 : ℚ)^3)^5 = (2 : ℚ)^15 := by norm_num
      have ht : (2 : ℚ)^15 ≠ 0 := by norm_num
      have hh := h ℚ _ _ _ ht hw hs
      rw [calculate m n _ _ _ ht hw hs] at hh
      apply (zpow_right_strictMono₀ (show (1 : ℚ) < 2^15 by norm_num)).injective
      simpa only [zpow_one] using hh
    · intro hm K _ w s t ht hw hs
      rw [calculate m n _ _ _ ht hw hs, hm, zpow_one]
  refine ⟨he, (he 2 3).mpr (by norm_num), ?_⟩
  intro m n hm hn h
  have hh := (he m n).mp h
  omega

noncomputable def exp43 : ℝ := exp (π*sqrt 43)

theorem read_off_j (j γ : ℤ) (hc : j = γ^3)
    (hj : |(j : ℝ) - (744 - exp43)| < 0.001)
    (he : |exp43 - 884736743.9998| ≤ 0.00005) :
    j = -884736000 ∧ γ = -960 := by
  obtain ⟨hl, hu⟩ := abs_lt.mp hj
  obtain ⟨el, eu⟩ := abs_le.mp he
  have lo : (-884736001 : ℝ) < j := by linarith
  have hi : (j : ℝ) < -884735999 := by linarith
  have lo' : (-884736001 : ℤ) < j := by exact_mod_cast lo
  have hi' : j < (-884735999 : ℤ) := by exact_mod_cast hi
  have hval : j = -884736000 := by omega
  refine ⟨hval, ?_⟩
  have e : γ ^ 3 = (-960 : ℤ)^3 := by rw [← hc, hval]; norm_num
  have hi : Function.Injective (fun x : ℤ => x^3) := (show Odd (3 : ℕ) by decide).strictMono_pow.injective
  exact hi e

end Arche.Lessons.Astra.ClaimsDevNtClassOneNineFivePlaces2.Numbers
