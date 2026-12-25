import Arche.Developments.AroundAPrime.Claim1
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.AroundAPrime.Claim2

/-!
Certificate for the claim `m2` of `dev.ring.points.near.around-a-prime`, stated at the end of "Near a point".
`q.den` is the denominator of the rational number `q` in lowest terms, and `Z5` is the ring of those `q` for which it is
not divisible by `5`.
-/

open Claim1

theorem prime_five : Prime (5 : ℤ) := Nat.prime_iff_prime_int.1 Nat.prime_five

/-- An integer other than `0` is a power of `5` times an integer that is not divisible by `5`. -/
theorem split {n : ℤ} (hn : n ≠ 0) : ∃ (i : ℕ) (a : ℤ), n = 5 ^ i * a ∧ ¬ 5 ∣ a :=
  ⟨_, (Int.finiteMultiplicity_iff.2 ⟨by decide, hn⟩ : FiniteMultiplicity 5 n).exists_eq_pow_mul_and_not_dvd⟩

/-- If `5ᵏ · a/b = 5ˡ · c/d` and `5` divides none of `b, c, d`, then `k ≤ l`. -/
theorem exponent_le {k l a b c d : ℤ} (hb : ¬ 5 ∣ b) (hc : ¬ 5 ∣ c) (hd : ¬ 5 ∣ d)
    (h : (5 : ℚ) ^ k * (a / b) = 5 ^ l * (c / d)) : k ≤ l := by
  by_contra hlt
  obtain ⟨n, hn⟩ : ∃ n : ℕ, k = l + (n + 1 : ℕ) := ⟨(k - l - 1).toNat, by omega⟩
  have b0 : (b : ℚ) ≠ 0 := by rintro h0; exact hb (by rw [Int.cast_eq_zero.1 h0]; exact dvd_zero 5)
  have d0 : (d : ℚ) ≠ 0 := by rintro h0; exact hd (by rw [Int.cast_eq_zero.1 h0]; exact dvd_zero 5)
  rw [hn, zpow_add₀ (by norm_num), zpow_natCast, mul_assoc,
    mul_right_inj' (zpow_ne_zero l (by norm_num : (5 : ℚ) ≠ 0))] at h
  field_simp at h
  have e : (5 : ℤ) * (5 ^ n * a * d) = b * c := by
    have : (5 : ℚ) * (5 ^ n * a * d) = b * c := by rw [← h]; ring
    exact_mod_cast this
  exact (prime_five.dvd_or_dvd ⟨_, e.symm⟩).elim hb hc

/-- Every rational number other than `0` is `5ᵏ · a/b` with exactly one integer `k`, where `5` divides neither of the
integers `a` and `b`. -/
theorem order {x : ℚ} (hx : x ≠ 0) :
    ∃! k : ℤ, ∃ a b : ℤ, ¬ 5 ∣ a ∧ ¬ 5 ∣ b ∧ x = 5 ^ k * (a / b) := by
  obtain ⟨i, a, ha, ha5⟩ := split (Rat.num_ne_zero.2 hx)
  obtain ⟨j, b, hb, hb5⟩ := split (Int.natCast_ne_zero.2 x.den_nz)
  have hb' : ((x.den : ℕ) : ℚ) = 5 ^ j * b := by exact_mod_cast hb
  have hx' : x = 5 ^ ((i : ℤ) - j) * (a / b) := by
    calc x = x.num / x.den := (Rat.num_div_den x).symm
      _ = 5 ^ i * a / (5 ^ j * b) := by rw [hb', ha]; push_cast; rfl
      _ = _ := by rw [zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast, mul_div_mul_comm]
  refine ⟨(i : ℤ) - j, ⟨a, b, ha5, hb5, hx'⟩, ?_⟩
  · rintro l ⟨c, d, hc, hd, h⟩
    exact le_antisymm (exponent_le hd ha5 hb5 (h.symm.trans hx'))
      (exponent_le hb5 hc hd (hx'.symm.trans h))

/-- For `v ≠ 0`, neither `v` nor `1/v` has a denominator divisible by `5` exactly if `5` divides neither the numerator
nor the denominator of `v`. -/
theorem den_inv {v : ℚ} (hv : v ≠ 0) : 5 ∣ (v⁻¹).den ↔ (5 : ℤ) ∣ v.num := by
  rw [Rat.inv_def, Rat.divInt_eq_div]
  have : ((v.den : ℤ) / v.num : ℚ) = v⁻¹ := by
    rw [Int.cast_natCast, ← inv_div, Rat.num_div_den]
  rw [this, Rat.den_inv_of_ne_zero hv, Int.natCast_dvd.symm]
  rfl

/-- The claim `m2`. -/
theorem certificate :
    (∀ x : ℚ, x ≠ 0 → ¬ 5 ∣ x.den →
      ∃! p : ℕ × ℚ, x = 5 ^ p.1 * p.2 ∧ ¬ 5 ∣ p.2.den ∧ ¬ 5 ∣ (1 / p.2).den) ∧
    ∀ g : Polynomial ℝ, g.eval 0 ≠ 0 → ∃ d > 0, ∀ x ∈ Set.Ioo (-d) d, g.eval x ≠ 0 := by
  constructor
  · intro x hx h5
    have parts : ∀ (k : ℕ) (v : ℚ), x = 5 ^ k * v → v ≠ 0 := by
      rintro k v h rfl
      exact hx (by rw [h, mul_zero])
    have h5' : ¬ (5 : ℤ) ∣ x.den := fun h => h5 (by exact_mod_cast h)
    obtain ⟨i, a, ha, ha5⟩ := split (Rat.num_ne_zero.2 hx)
    have e : x = 5 ^ i * (a / (x.den : ℤ)) := by
      conv_lhs => rw [← Rat.num_div_den x, ha]
      push_cast
      ring
    have v0 := parts _ _ e
    refine ⟨(i, a / (x.den : ℤ)), ⟨e, ?_, ?_⟩, ?_⟩
    · exact mem_Z5.1 (div_mem _ _ (by rintro p rfl; exact h5'))
    · change ¬ 5 ∣ (1 / ((a : ℚ) / (x.den : ℤ))).den
      rw [one_div_div]
      exact mem_Z5.1 (div_mem _ _ (by rintro p rfl; exact ha5))
    · rintro ⟨k, v⟩ ⟨h, hv, hv'⟩
      dsimp only at h hv hv'
      have w0 := parts _ _ h
      rw [one_div, den_inv w0] at hv'
      have hv5 : ¬ (5 : ℤ) ∣ v.den := fun h => hv (by exact_mod_cast h)
      have hv2 : v = v.num / (v.den : ℤ) := by rw [Int.cast_natCast, Rat.num_div_den]
      have h1 : (5 : ℚ) ^ (k : ℤ) * (v.num / (v.den : ℤ)) = 5 ^ (i : ℤ) * (a / (x.den : ℤ)) := by
        rw [← hv2, zpow_natCast, zpow_natCast, ← h, ← e]
      have hk : k = i := by
        have := exponent_le hv5 ha5 h5' h1
        have := exponent_le h5' hv' hv5 h1.symm
        omega
      subst hk
      exact Prod.ext rfl (mul_left_cancel₀ (pow_ne_zero k (by norm_num : (5 : ℚ) ≠ 0)) (h.symm.trans e))
  · intro g hg
    obtain ⟨d, hd, h⟩ := Metric.isOpen_iff.1 (isOpen_ne_fun g.continuous continuous_const) 0 hg
    refine ⟨d, hd, fun x hx => h ?_⟩
    rwa [Real.ball_eq_Ioo, zero_sub, zero_add]

end Arche.Developments.AroundAPrime.Claim2
