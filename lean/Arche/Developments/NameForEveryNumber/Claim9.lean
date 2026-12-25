import Arche.Developments.NameForEveryNumber.Common
import Arche.Developments.NameForEveryNumber.Claim8
import Mathlib.Analysis.SpecialFunctions.Log.Base

set_option autoImplicit false

namespace Arche.Developments.NameForEveryNumber.Claim9

/-!
Certificate for the claim `m9` of `dev.nt.approx.convergents.name-for-every-number`, the problem
"Why twelve keys?". The digit `a_k` of `α` is `a α k`, and the convergent at the place `k` is
`p α (k + 1) / q α (k + 1)`; see `Common.lean`.
-/

open Arche.Lessons.Approximation.ContinuedFraction

noncomputable section

/-- The fifth, measured in octaves: `log₂ (3/2)`. -/
def fifth : ℝ := Real.logb 2 (3 / 2)

/-- No power of `2` is a power of `3`, by parity. -/
lemma parity (m n : ℕ) (hm : 1 ≤ m) : 2 ^ m ≠ 3 ^ n := fun h => by
  have e : Even (2 ^ m) := (even_two).pow_of_ne_zero (by omega)
  have o : Odd (3 ^ n) := Odd.pow (by decide)
  rw [h] at e
  exact (Nat.not_even_iff_odd.mpr o) e

/-- (a) No division of the octave into equal steps has an exact fifth. -/
theorem no_exact_fifth (m n : ℕ) (_hm : 1 ≤ m) (hn : 1 ≤ n) :
    (2 : ℝ) ^ ((m : ℝ) / n) ≠ 3 / 2 := fun h => by
  have n0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have e : (2 : ℝ) ^ m = (3 / 2) ^ n := by
    rw [← h, ← Real.rpow_natCast (2 ^ _) n, ← Real.rpow_mul (by norm_num), div_mul_cancel₀ _ n0,
      Real.rpow_natCast]
  rw [div_pow, eq_div_iff (by positivity), ← pow_add] at e
  exact parity (m + n) n (by omega) (by exact_mod_cast e)

lemma two_pow_fifth : (2 : ℝ) ^ fifth = 3 / 2 :=
  Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)

lemma fifth_pos : 0 < fifth := Real.logb_pos (by norm_num) (by norm_num)

theorem fifth_irrational : Irrational fifth := by
  rintro ⟨r, hr⟩
  have r0 : 0 < r := by
    have := fifth_pos
    rw [← hr] at this
    exact_mod_cast this
  have c : (r : ℝ) = (r.num.toNat : ℝ) / r.den := by
    have n : ((r.num.toNat : ℕ) : ℝ) = (r.num : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (Rat.num_pos.mpr r0).le
    rw [n]
    exact_mod_cast (Rat.num_div_den r).symm
  refine no_exact_fifth r.num.toNat r.den ?_ r.den_pos ?_
  · have := Rat.num_pos.mpr r0
    omega
  · rw [← c, hr, two_pow_fifth]

/-- A comparison of a power of `2` with a power of `3` bounds the number from below. -/
lemma lower (m n : ℕ) (hn : 0 < n) (h : 2 ^ (m + n) < 3 ^ n) : (m : ℝ) / n < fifth := by
  have N : (0 : ℝ) < n := by exact_mod_cast hn
  rw [fifth, Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num),
    ← pow_lt_pow_iff_left₀ (by positivity) (by norm_num) hn.ne', ← Real.rpow_natCast (2 ^ _) n,
    ← Real.rpow_mul (by norm_num), div_mul_cancel₀ _ N.ne', Real.rpow_natCast, div_pow,
    lt_div_iff₀ (by positivity), ← pow_add]
  exact_mod_cast h

/-- And the other way round from above. -/
lemma upper (m n : ℕ) (hn : 0 < n) (h : 3 ^ n < 2 ^ (m + n)) : fifth < (m : ℝ) / n := by
  have N : (0 : ℝ) < n := by exact_mod_cast hn
  rw [fifth, Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num),
    ← pow_lt_pow_iff_left₀ (by norm_num) (by positivity) hn.ne', ← Real.rpow_natCast (2 ^ _) n,
    ← Real.rpow_mul (by norm_num), div_mul_cancel₀ _ N.ne', Real.rpow_natCast, div_pow,
    div_lt_iff₀ (by positivity), ← pow_add]
  exact_mod_cast h

/-- Seven decimal places, from `2^50508 < 3^31867` and `3^15601 < 2^24727`. -/
theorem bounds : 0.5849625 < fifth ∧ fifth < 0.5849626 := by
  have l := lower 18641 31867 (by norm_num) (by decide +kernel)
  have u := upper 9126 15601 (by norm_num) (by decide +kernel)
  constructor
  · refine lt_trans ?_ l; norm_num
  · refine u.trans ?_; norm_num

/-- One step of the calculation of the digits: the rest is `A/B`, and the digit is `d`. -/
lemma step {n : ℕ} {A B : ℝ} (T : t fifth n = A / B) (B0 : 0 < B) (d : ℤ) (l : d * B < A)
    (u : A < (d + 1) * B) : a fifth n = d ∧ t fifth (n + 1) = B / (A - d * B) := by
  have f : a fifth n = d := by
    rw [a, T, Int.floor_eq_iff, le_div_iff₀ B0, div_lt_iff₀ B0]
    exact ⟨l.le, u⟩
  refine ⟨f, ?_⟩
  change 1 / (t fifth n - (a fifth n : ℝ)) = _
  rw [f, T, show A / B - (d : ℝ) = (A - d * B) / B by field_simp, one_div_div]

/-- The first seven digits. -/
lemma digits : a fifth 0 = 0 ∧ a fifth 1 = 1 ∧ a fifth 2 = 1 ∧ a fifth 3 = 2 ∧ a fifth 4 = 2 ∧
    a fifth 5 = 3 ∧ a fifth 6 = 1 := by
  obtain ⟨l, u⟩ := bounds
  obtain ⟨a0, t1⟩ := step (n := 0) (A := fifth) (B := 1) (by rw [div_one]; rfl) one_pos 0
    (by push_cast; linarith) (by push_cast; linarith)
  obtain ⟨a1, t2⟩ := step t1 (by push_cast; linarith) 1 (by push_cast; linarith)
    (by push_cast; linarith)
  obtain ⟨a2, t3⟩ := step t2 (by push_cast; linarith) 1 (by push_cast; linarith)
    (by push_cast; linarith)
  obtain ⟨a3, t4⟩ := step t3 (by push_cast; linarith) 2 (by push_cast; linarith)
    (by push_cast; linarith)
  obtain ⟨a4, t5⟩ := step t4 (by push_cast; linarith) 2 (by push_cast; linarith)
    (by push_cast; linarith)
  obtain ⟨a5, t6⟩ := step t5 (by push_cast; linarith) 3 (by push_cast; linarith)
    (by push_cast; linarith)
  obtain ⟨a6, -⟩ := step t6 (by push_cast; linarith) 1 (by push_cast; linarith)
    (by push_cast; linarith)
  exact ⟨a0, a1, a2, a3, a4, a5, a6⟩

/-- The claim `m9`. -/
theorem certificate :
    -- α = log₂ (3/2) is irrational, and no p, q ≥ 1 satisfy 2^(p/q) = 3/2
    Irrational (Real.logb 2 (3 / 2)) ∧
    (¬ ∃ p q : ℕ, 1 ≤ p ∧ 1 ≤ q ∧ (2 : ℝ) ^ ((p : ℝ) / q) = 3 / 2) ∧
    -- seven decimal places
    (0.5849625 ≤ Real.logb 2 (3 / 2) ∧ Real.logb 2 (3 / 2) < 0.5849626) ∧
    -- the first seven digits
    (List.range 7).map (a (Real.logb 2 (3 / 2))) = [0, 1, 1, 2, 2, 3, 1] ∧
    -- the convergents at the places 0 to 6
    (List.range 7).map (fun k => (p (Real.logb 2 (3 / 2)) (k + 1), q (Real.logb 2 (3 / 2)) (k + 1))) =
      [(0, 1), (1, 1), (1, 2), (3, 5), (7, 12), (24, 41), (31, 53)] ∧
    -- the error of twelve steps, measured in steps
    ((0.0195 : ℝ) < |12 * Real.logb 2 (3 / 2) - 7| ∧ |12 * Real.logb 2 (3 / 2) - 7| < 0.0196) ∧
    -- every other pair with 1 ≤ q < 41 is worse
    (∀ p q : ℤ, 1 ≤ q → q < 41 → ¬ (q = 12 ∧ p = 7) →
      |12 * Real.logb 2 (3 / 2) - 7| < |q * Real.logb 2 (3 / 2) - p|) ∧
    -- but as a distance of the tones, 29 steps are better than 12
    ∃ p : ℤ, |Real.logb 2 (3 / 2) - p / 29| < |Real.logb 2 (3 / 2) - 7 / 12| := by
  change Irrational fifth ∧ _ ∧ (0.5849625 ≤ fifth ∧ fifth < 0.5849626) ∧
    (List.range 7).map (a fifth) = _ ∧
    (List.range 7).map (fun k => (p fifth (k + 1), q fifth (k + 1))) = _ ∧
    ((0.0195 : ℝ) < |12 * fifth - 7| ∧ |12 * fifth - 7| < 0.0196) ∧
    (∀ p q : ℤ, 1 ≤ q → q < 41 → ¬ (q = 12 ∧ p = 7) → |12 * fifth - 7| < |q * fifth - p|) ∧
    ∃ p : ℤ, |fifth - p / 29| < |fifth - 7 / 12|
  obtain ⟨l, u⟩ := bounds
  obtain ⟨a0, a1, a2, a3, a4, a5, a6⟩ := digits
  refine ⟨fifth_irrational, fun ⟨m, n, hm, hn, h⟩ => no_exact_fifth m n hm hn h, ⟨l.le, u⟩, ?_, ?_,
    ?_, fun y x h1 h2 ne => ?_, 17, ?_⟩
  · rw [show List.range 7 = [0, 1, 2, 3, 4, 5, 6] by decide]
    simp [a0, a1, a2, a3, a4, a5, a6]
  · rw [show List.range 7 = [0, 1, 2, 3, 4, 5, 6] by decide]
    norm_num [p, q, a0, a1, a2, a3, a4, a5, a6]
  · rw [abs_of_pos (by linarith)]; constructor <;> linarith
  · -- the claim m8 for the convergents 7/12 and 24/41, with its case of equality
    obtain ⟨h, e⟩ := Claim8.strong fifth 12 7 41 24 (by norm_num) (by norm_num)
      (mul_neg_of_pos_of_neg (by push_cast; linarith) (by push_cast; linarith)) x y h1 h2
    push_cast at h e
    exact lt_of_le_of_ne h fun c => ne (e c.symm)
  · rw [abs_of_neg (by push_cast; linarith), abs_of_pos (by linarith)]
    push_cast
    linarith

end

end Arche.Developments.NameForEveryNumber.Claim9
