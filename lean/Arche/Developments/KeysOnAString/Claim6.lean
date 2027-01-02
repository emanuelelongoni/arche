import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.KeysOnAString.Claim6

/-!
Certificate for the claim `m6` of `dev.phys.observers.one-constant.keys-on-a-string`, stated in the
section "Ask the thread" and in the pause on the unit of time.
-/

/-- Claim `m6`. (1) If the time `T > 0` is measured as `T'` with a relative error of at most `1/100`,
then `T' > 0`, and `4π² l / T'²` differs from `g = 4π² l / T²` by at most `21/1000` of `g`. (2) A unit of
time of `u` seconds is `1/u` times smaller than the second, so it multiplies the number `9.8` of `g` by
`u²`. For `u > 0` the result is `1` exactly if `u = √(1/9.8)`, and this lies between `0.319` and
`0.320`. -/
theorem certificate :
    (∀ l T T' : ℝ, 0 < l → 0 < T → |T' - T| ≤ T / 100 → 0 < T' ∧
      |4 * Real.pi ^ 2 * l / T' ^ 2 - 4 * Real.pi ^ 2 * l / T ^ 2| ≤
        21 / 1000 * (4 * Real.pi ^ 2 * l / T ^ 2)) ∧
    (∀ u : ℝ, 0 < u → (9.8 * (1 / u) ^ (-2 : ℤ) = 1 ↔ u = √(1 / 9.8))) ∧
    0.319 < √(1 / 9.8 : ℝ) ∧ √(1 / 9.8 : ℝ) < 0.320 := by
  refine ⟨fun l T T' hl hT h => ?_, fun u hu => ?_, Real.lt_sqrt_of_sq_lt (by norm_num),
    (Real.sqrt_lt' (by norm_num)).2 (by norm_num)⟩
  · obtain ⟨h1, h2⟩ := abs_le.1 h
    have hT' : 0 < T' := by linarith
    refine ⟨hT', ?_⟩
    have hK : 0 < 4 * Real.pi ^ 2 * l := by positivity
    generalize 4 * Real.pi ^ 2 * l = K at hK
    have lo : (99 / 100 * T) ^ 2 ≤ T' ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have hi : T' ^ 2 ≤ (101 / 100 * T) ^ 2 := pow_le_pow_left₀ hT'.le (by linarith) 2
    have hT2 : 0 < T ^ 2 := by positivity
    have u1 : K / T' ^ 2 ≤ 1021 / 1000 * (K / T ^ 2) := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hT2]
      nlinarith
    have u2 : 979 / 1000 * (K / T ^ 2) ≤ K / T' ^ 2 := by
      rw [← mul_div_assoc, div_le_div_iff₀ hT2 (by positivity)]
      nlinarith
    rw [abs_le]; constructor <;> linarith
  · have e : (9.8 : ℝ) * (1 / u) ^ (-2 : ℤ) = 9.8 * u ^ 2 := by
      rw [zpow_neg, zpow_ofNat]; field_simp
    rw [e, eq_comm (b := √(1 / 9.8)), Real.sqrt_eq_iff_mul_self_eq (by norm_num) hu.le]
    constructor <;> intro h <;> linarith

end Arche.Developments.KeysOnAString.Claim6
