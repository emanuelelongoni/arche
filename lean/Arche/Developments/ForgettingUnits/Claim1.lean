import Mathlib.NumberTheory.Zsqrtd.ToReal
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.ForgettingUnits.Claim1

/-!
Certificate for the claim `m1` of `dev.ring.factors.associates.forgetting-units`, stated in the
opening and in "Can one go on?".
The numbers `a + b √2` with integers `a`, `b` are Mathlib's ring `ℤ√2`; `⟨a, b⟩` stands for
`a + b √2`, and `sqrtd` for `√2`.
-/

open Zsqrtd

/-- The number `a + b √2` as a real number. -/
noncomputable def toR : ℤ√2 →+* ℝ := Zsqrtd.toReal (by norm_num)

/-- The whole number `N(a + b √2) = |a² - 2b²|`. -/
def N (x : ℤ√2) : ℕ := (x.re ^ 2 - 2 * x.im ^ 2).natAbs

/-- `N` is the absolute value of Mathlib's norm. -/
theorem N_eq (x : ℤ√2) : N x = x.norm.natAbs := by
  rw [N, norm_def]; congr 1; ring

/-- An element with `N = 7` is irreducible. -/
theorem irreducible_of_N {z : ℤ√2} (hz : N z = 7) : Irreducible z := by
  rw [N_eq] at hz
  refine ⟨fun hu => ?_, fun x y h => ?_⟩
  · rw [← norm_eq_one_iff, hz] at hu
    omega
  · rw [h, norm_mul, Int.natAbs_mul] at hz
    rw [← norm_eq_one_iff, ← norm_eq_one_iff]
    exact (Nat.prime_mul_iff.1 (hz ▸ (by norm_num : Nat.Prime 7))).elim
      (fun k => Or.inr k.2) (fun k => Or.inl k.2)

/-- The ring lies in the real numbers, with `⟨a, b⟩` as `a + b √2`. In it
`7 = (3 + √2)(3 - √2) = (5 + 3√2)(5 - 3√2)`. The number `N(x) = |a² - 2b²|` respects products, it
is `1` exactly for the units, and it is `7` for the four factors. The four factors are
irreducible. -/
theorem certificate :
    (Function.Injective toR ∧ ∀ x : ℤ√2, toR x = x.re + x.im * √2) ∧
    (7 : ℤ√2) = (3 + sqrtd) * (3 - sqrtd) ∧ (7 : ℤ√2) = (5 + 3 * sqrtd) * (5 - 3 * sqrtd) ∧
    (∀ x y : ℤ√2, N (x * y) = N x * N y) ∧ (∀ x : ℤ√2, N x = 1 ↔ IsUnit x) ∧
    (N (3 + sqrtd) = 7 ∧ N (3 - sqrtd) = 7 ∧ N (5 + 3 * sqrtd) = 7 ∧ N (5 - 3 * sqrtd) = 7) ∧
    Irreducible (3 + sqrtd : ℤ√2) ∧ Irreducible (3 - sqrtd : ℤ√2) ∧
    Irreducible (5 + 3 * sqrtd : ℤ√2) ∧ Irreducible (5 - 3 * sqrtd : ℤ√2) := by
  refine ⟨⟨Zsqrtd.toReal_injective _ fun n h => ?_, fun x => by simp [toR, Zsqrtd.toReal]⟩,
    by decide, by decide, fun x y => by simp only [N_eq, norm_mul, Int.natAbs_mul],
    fun x => by rw [N_eq, norm_eq_one_iff], by decide,
    irreducible_of_N (by decide), irreducible_of_N (by decide),
    irreducible_of_N (by decide), irreducible_of_N (by decide)⟩
  have h1 : -2 < n := by nlinarith
  have h2 : n < 2 := by nlinarith
  interval_cases n <;> omega

end Arche.Developments.ForgettingUnits.Claim1
