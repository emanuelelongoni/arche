import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.NumberTheory.Zsqrtd.ToReal
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.ForgettingUnits.Claim6

/-!
Certificate for the claim `m6` of `dev.ring.factors.associates.forgetting-units`, stated in the
problem "All units".
The numbers `a + b √2` with integers `a`, `b` are Mathlib's ring `ℤ√2`. Where they are compared,
they are taken as real numbers by `toR`.
-/

open Zsqrtd

/-- The number `a + b √2` as a real number. -/
noncomputable def toR : ℤ√2 →+* ℝ := Zsqrtd.toReal (by norm_num)

/-- `toR` sends `a + b √2` to what it says. -/
theorem toR_apply (x : ℤ√2) : toR x = x.re + x.im * √2 := by simp [toR, Zsqrtd.toReal]

/-- Different elements of the ring are different real numbers. -/
theorem toR_injective : Function.Injective toR :=
  Zsqrtd.toReal_injective _ fun n h => by
    have h1 : -2 < n := by nlinarith
    have h2 : n < 2 := by nlinarith
    interval_cases n <;> omega

/-- The unit `w = 1 + √2`, with the inverse `√2 - 1`. -/
def w : (ℤ√2)ˣ := ⟨1 + sqrtd, sqrtd - 1, by decide, by decide⟩

theorem toR_w : toR w = 1 + √2 := by
  rw [show (w : ℤ√2) = ⟨1, 1⟩ by decide, toR_apply]; norm_num

/-- No unit lies strictly between `1` and `1 + √2`. -/
theorem gap (x : ℤ√2) (hu : IsUnit x) : ¬ (1 < toR x ∧ toR x < 1 + √2) := by
  rintro ⟨h1, h2⟩
  have s0 : 0 < √2 := Real.sqrt_pos.2 (by norm_num)
  have s2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have s3 : √2 < 2 := by nlinarith
  have hn : (x.norm : ℝ) = toR x * (x.re - x.im * √2) := by
    rw [toR_apply, norm_def]; push_cast; linear_combination (x.im : ℝ) * x.im * s2
  have hy : -1 < (x.re - x.im * √2 : ℝ) ∧ (x.re - x.im * √2 : ℝ) < 1 := by
    rw [isUnit_iff_norm_isUnit, Int.isUnit_iff] at hu
    rcases hu with h | h <;> rw [h] at hn <;> push_cast at hn <;> constructor <;> nlinarith
  rw [toR_apply] at h1 h2
  have ha : x.re = 1 := by
    have a1 : (0 : ℝ) < x.re := by linarith
    have a2 : (x.re : ℝ) < 2 := by linarith
    have a1' : 0 < x.re := by exact_mod_cast a1
    have a2' : x.re < 2 := by exact_mod_cast a2
    omega
  rw [ha] at h1 h2
  push_cast at h1 h2
  have b1 : (0 : ℝ) < x.im := by by_contra h; nlinarith
  have b2 : (x.im : ℝ) < 1 := by by_contra h; nlinarith
  have b1' : 0 < x.im := by exact_mod_cast b1
  have b2' : x.im < 1 := by exact_mod_cast b2
  omega

/-- A unit that is positive as a real number is a power of `1 + √2`. -/
theorem positive (x : (ℤ√2)ˣ) (hx : 0 < toR x) : ∃ n : ℤ, x = w ^ n := by
  have hw : 1 < toR w := by rw [toR_w]; linarith [Real.sqrt_pos.2 (show (0 : ℝ) < 2 by norm_num)]
  have hw0 : 0 < toR w := one_pos.trans hw
  obtain ⟨n, h1, h2⟩ := exists_mem_Ico_zpow hx hw
  have hz : ∀ k : ℤ, toR ((w ^ k : (ℤ√2)ˣ) : ℤ√2) = toR w ^ k := fun k => by
    have := congrArg Units.val (map_zpow (Units.map (toR : ℤ√2 →* ℝ)) w k)
    rw [Units.val_zpow_eq_zpow_val] at this
    exact this
  have hm : toR ((x * w ^ (-n) : (ℤ√2)ˣ) : ℤ√2) = toR x * (toR w ^ n)⁻¹ := by
    rw [Units.val_mul, map_mul, hz, zpow_neg]
  have hp : 0 < toR w ^ n := zpow_pos hw0 n
  have h3 : 1 ≤ toR x * (toR w ^ n)⁻¹ := by rwa [← div_eq_mul_inv, one_le_div hp]
  have h4 : toR x * (toR w ^ n)⁻¹ < toR w := by
    rwa [← div_eq_mul_inv, div_lt_iff₀ hp, ← zpow_one_add₀ hw0.ne', add_comm]
  rw [← hm] at h3 h4
  rcases h3.eq_or_lt with h | h
  · refine ⟨n, ?_⟩
    have : x * w ^ (-n) = 1 := Units.ext (toR_injective (by rw [← h, Units.val_one, map_one]))
    rwa [zpow_neg, mul_inv_eq_one] at this
  · exact absurd ⟨h, toR_w ▸ h4⟩ (gap _ (Units.isUnit _))

/-- The ring lies in the real numbers, with `⟨a, b⟩` as `a + b √2`. No unit `x` of it satisfies
`1 < x < 1 + √2`. The number `w = 1 + √2` is a unit, and the units are exactly the numbers `wⁿ` and
`-wⁿ` with integers `n`. -/
theorem certificate :
    (Function.Injective toR ∧ ∀ x : ℤ√2, toR x = x.re + x.im * √2) ∧
    (∀ x : ℤ√2, IsUnit x → ¬ (1 < toR x ∧ toR x < 1 + √2)) ∧
    (w : ℤ√2) = 1 + sqrtd ∧
    (∀ x : ℤ√2, IsUnit x ↔
      ∃ n : ℤ, x = ((w ^ n : (ℤ√2)ˣ) : ℤ√2) ∨ x = -((w ^ n : (ℤ√2)ˣ) : ℤ√2)) := by
  refine ⟨⟨toR_injective, toR_apply⟩, gap, rfl, fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨x, rfl⟩
    have h0 : toR x ≠ 0 := (x.isUnit.map toR).ne_zero
    rcases h0.lt_or_gt with h | h
    · obtain ⟨n, hn⟩ := positive (-x) (by rw [Units.val_neg, map_neg]; linarith)
      exact ⟨n, Or.inr (by rw [← hn, Units.val_neg, neg_neg])⟩
    · obtain ⟨n, hn⟩ := positive x h
      exact ⟨n, Or.inl (by rw [← hn])⟩
  · rintro ⟨n, rfl | rfl⟩
    · exact Units.isUnit _
    · exact (Units.isUnit _).neg

end Arche.Developments.ForgettingUnits.Claim6
