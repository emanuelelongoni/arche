import Arche.Lessons.Physics.Scaling
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.FilmWithoutAClock.Claim2

open Arche.Lessons.Physics.Scaling

/-!
Certificate for the claim `m2` of `dev.phys.observers.scale-free.film-without-a-clock`, stated in the
section "Is that really all?". Functions on the positive integers are functions on `ℕ` of which only
the values at `n ≥ 1` are used.
-/

/-- Claim `m2`. (1) `3^12 = 531441` lies between `2^19` and `2^20`. (2) A positive real number all of
whose powers lie between two positive bounds is `1`. (3) Let `f` have positive values, turn products
into products and never fall, and let `f(2) = 2^p`. Then `f(3)^12` and `(3^p)^12` lie between
`2^(19p)` and `2^(20p)`; every power of `f(3)/3^p` lies between `2^(-p)` and `2^p`; and `f(n) = n^p`
for all `n ≥ 1`. -/
theorem certificate :
    ((3 : ℕ) ^ 12 = 531441 ∧ (2 : ℕ) ^ 19 < 3 ^ 12 ∧ (3 : ℕ) ^ 12 < 2 ^ 20) ∧
    (∀ x b B : ℝ, 0 < x → 0 < b → 0 < B → (∀ m : ℕ, 1 ≤ m → b ≤ x ^ m ∧ x ^ m ≤ B) → x = 1) ∧
    ∀ (f : ℕ → ℝ) (p : ℝ), (∀ n, 1 ≤ n → 0 < f n) →
      (∀ n k, 1 ≤ n → 1 ≤ k → f (n * k) = f n * f k) →
      (∀ n k, 1 ≤ n → n ≤ k → f n ≤ f k) → f 2 = 2 ^ p →
      ((2 : ℝ) ^ (19 * p) ≤ f 3 ^ 12 ∧ f 3 ^ 12 ≤ (2 : ℝ) ^ (20 * p) ∧
        (2 : ℝ) ^ (19 * p) ≤ ((3 : ℝ) ^ p) ^ 12 ∧ ((3 : ℝ) ^ p) ^ 12 ≤ (2 : ℝ) ^ (20 * p)) ∧
      (∀ m : ℕ, 1 ≤ m → (2 : ℝ) ^ (-p) ≤ (f 3 / 3 ^ p) ^ m ∧ (f 3 / 3 ^ p) ^ m ≤ 2 ^ p) ∧
      ∀ n : ℕ, 1 ≤ n → f n = (n : ℝ) ^ p := by
  refine ⟨by norm_num, fun x b B hx hb hB h => ?_, fun f p hpos hmul hmono h2 => ?_⟩
  · refine eq_one_of_bounded hx (lt_max_of_lt_left hB : 0 < max B b⁻¹) fun m hm =>
      ⟨le_trans ?_ (h m hm).1, (h m hm).2.trans (le_max_left _ _)⟩
    exact inv_le_of_inv_le₀ hb (le_max_right _ _)
  · have h1 : f 1 = 1 := by
      have := hmul 1 1 le_rfl le_rfl
      rw [mul_one] at this
      exact (mul_eq_left₀ (hpos 1 le_rfl).ne').1 this.symm
    obtain ⟨q, hq, hf⟩ := power_of_mul h1 hpos hmono hmul
    have hqp : q = p := by
      have := hf 2 (by norm_num)
      rw [h2] at this
      exact ((Real.rpow_right_inj (by norm_num) (by norm_num)).1 this).symm
    subst hqp
    have h3 : f 3 = (3 : ℝ) ^ q := by simpa using hf 3 (by norm_num)
    have e (x : ℝ) (hx : 0 ≤ x) (k : ℕ) : (x ^ k) ^ q = x ^ ((k : ℝ) * q) := by
      rw [Real.rpow_mul hx, Real.rpow_natCast]
    have e3 : ((3 : ℝ) ^ q) ^ 12 = (3 ^ 12 : ℝ) ^ q := by
      rw [e 3 (by norm_num), mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
    have lo : (2 : ℝ) ^ (19 * q) ≤ ((3 : ℝ) ^ q) ^ 12 := by
      have := e 2 (by norm_num) 19
      push_cast at this
      rw [e3, ← this]
      exact Real.rpow_le_rpow (by norm_num) (by norm_num) hq
    have hi : ((3 : ℝ) ^ q) ^ 12 ≤ (2 : ℝ) ^ (20 * q) := by
      have := e 2 (by norm_num) 20
      push_cast at this
      rw [e3, ← this]
      exact Real.rpow_le_rpow (by norm_num) (by norm_num) hq
    refine ⟨⟨h3 ▸ lo, h3 ▸ hi, lo, hi⟩, fun m _ => ?_, hf⟩
    rw [h3, div_self (by positivity), one_pow]
    exact ⟨Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith),
      Real.one_le_rpow (by norm_num) hq⟩

end Arche.Developments.FilmWithoutAClock.Claim2
