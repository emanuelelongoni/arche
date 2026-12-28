import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.NeverAgain.Claim1

/-!
Certificate for the claim `m1` of `dev.ring.gauss.directions.never-again`, the section
"An exact question".
-/

/-- Modulo `5` the powers of `2 + i` alternate between `2 + i` and `3 + 4i`. -/
theorem remainders (k : ℕ) :
    (((⟨2, 1⟩ : GaussianInt) ^ (2 * k + 1)).re % 5 = 2 ∧
      ((⟨2, 1⟩ : GaussianInt) ^ (2 * k + 1)).im % 5 = 1) ∧
    (((⟨2, 1⟩ : GaussianInt) ^ (2 * k + 2)).re % 5 = 3 ∧
      ((⟨2, 1⟩ : GaussianInt) ^ (2 * k + 2)).im % 5 = 4) := by
  have next : ∀ m : ℕ, ((⟨2, 1⟩ : GaussianInt) ^ (m + 1)).re =
        2 * ((⟨2, 1⟩ : GaussianInt) ^ m).re - ((⟨2, 1⟩ : GaussianInt) ^ m).im ∧
      ((⟨2, 1⟩ : GaussianInt) ^ (m + 1)).im =
        ((⟨2, 1⟩ : GaussianInt) ^ m).re + 2 * ((⟨2, 1⟩ : GaussianInt) ^ m).im := fun m => by
    rw [pow_succ, Zsqrtd.re_mul, Zsqrtd.im_mul]
    constructor <;> ring
  induction k with
  | zero => decide
  | succ k ih =>
    have a := next (2 * k + 2)
    have b := next (2 * k + 3)
    rw [show 2 * (k + 1) + 1 = 2 * k + 2 + 1 by ring, show 2 * (k + 1) + 2 = 2 * k + 3 + 1 by ring]
    rw [show 2 * k + 3 = 2 * k + 2 + 1 by ring] at b ⊢
    omega

/-- The claim `m1`. The first part is about the integers `Im (2 + i)^n`, computed among the Gaussian
integers; the second about the complex numbers `(2 + i)^n`. -/
theorem certificate :
    (∀ n : ℕ, 1 ≤ n →
      (Odd n → ((⟨2, 1⟩ : GaussianInt) ^ n).im ≡ 1 [ZMOD 5]) ∧
      (Even n → ((⟨2, 1⟩ : GaussianInt) ^ n).im ≡ 4 [ZMOD 5])) ∧
    (∀ n : ℕ, ((2 + Complex.I) ^ n).im = (((⟨2, 1⟩ : GaussianInt) ^ n).im : ℤ)) ∧
    (∀ n : ℕ, 1 ≤ n → ¬ ∃ r : ℝ, (2 + Complex.I) ^ n = r) := by
  have odd : ∀ n : ℕ, Odd n → ((⟨2, 1⟩ : GaussianInt) ^ n).im % 5 = 1 := by
    rintro _ ⟨k, rfl⟩
    exact (remainders k).1.2
  have even : ∀ n : ℕ, 1 ≤ n → Even n → ((⟨2, 1⟩ : GaussianInt) ^ n).im % 5 = 4 := by
    rintro n hn ⟨k, rfl⟩
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [show j + 1 + (j + 1) = 2 * j + 2 by ring]
    exact (remainders j).2.2
  have cast : ∀ n : ℕ,
      ((2 + Complex.I) ^ n).im = (((⟨2, 1⟩ : GaussianInt) ^ n).im : ℤ) := fun n => by
    rw [GaussianInt.intCast_im, map_pow]
    simp [GaussianInt.toComplex_def]
  refine ⟨fun n hn => ⟨odd n, even n hn⟩, cast, ?_⟩
  rintro n hn ⟨r, hr⟩
  have h := cast n
  rw [hr, Complex.ofReal_im] at h
  have h0 : ((⟨2, 1⟩ : GaussianInt) ^ n).im = 0 := by exact_mod_cast h.symm
  rcases Nat.even_or_odd n with e | o
  · have := even n hn e
    omega
  · have := odd n o
    omega

end Arche.Developments.NeverAgain.Claim1
