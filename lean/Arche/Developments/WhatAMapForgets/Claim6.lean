import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.WhatAMapForgets.Claim6

/-!
Certificate for the claim `m6` of `dev.set.maps.quotient.what-a-map-forgets`, the problem
"How not to add fractions". Numerators and denominators are integers, and the fractions are rational
numbers.
-/

/-- Part 2: the differences are `d (q - p) / (b + d)` and `b (q - p) / (b + d)`. -/
theorem between {a b c d : ℤ} (hb : 0 < b) (hd : 0 < d) (h : (a : ℚ) / b < (c : ℚ) / d) :
    (a : ℚ) / b < ((a + c : ℤ) : ℚ) / ((b + d : ℤ) : ℚ) ∧
      ((a + c : ℤ) : ℚ) / ((b + d : ℤ) : ℚ) < (c : ℚ) / d := by
  have hb' : (0 : ℚ) < b := by exact_mod_cast hb
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  have hs : (0 : ℚ) < b + d := add_pos hb' hd'
  have pos : 0 < (c : ℚ) / d - (a : ℚ) / b := sub_pos.2 h
  push_cast
  constructor
  · have e : ((a : ℚ) + c) / (b + d) - a / b = d * ((c : ℚ) / d - a / b) / (b + d) := by
      field_simp
      ring
    exact sub_pos.1 (e ▸ div_pos (mul_pos hd' pos) hs)
  · have e : (c : ℚ) / d - ((a : ℚ) + c) / (b + d) = b * ((c : ℚ) / d - a / b) / (b + d) := by
      field_simp
      ring
    exact sub_pos.1 (e ▸ div_pos (mul_pos hb' pos) hs)

/-- Part 3: with `(s - p) / (q - p) = m / n` and a common denominator `k` of `p` and `q`, take the
denominators `(n - m) k` and `m k`. -/
theorem every {p q s : ℚ} (h1 : p < s) (h2 : s < q) :
    ∃ a b c d : ℤ, 0 < b ∧ 0 < d ∧ p = (a : ℚ) / b ∧ q = (c : ℚ) / d ∧
      ((a + c : ℤ) : ℚ) / ((b + d : ℤ) : ℚ) = s := by
  have hpq : 0 < q - p := sub_pos.2 (h1.trans h2)
  obtain ⟨μ, hμ⟩ : ∃ μ : ℚ, μ = (s - p) / (q - p) := ⟨_, rfl⟩
  have μ0 : 0 < μ := hμ ▸ div_pos (sub_pos.2 h1) hpq
  have μ1 : μ < 1 := by
    rw [hμ, div_lt_one hpq]
    linarith
  have hs : s = (1 - μ) * p + μ * q := by
    have : μ * (q - p) = s - p := by rw [hμ, div_mul_cancel₀ _ hpq.ne']
    linarith
  -- `μ = m / n` with `0 < m < n`
  obtain ⟨m, n, hm, hmn, e⟩ : ∃ m n : ℤ, 0 < m ∧ m < n ∧ μ = (m : ℚ) / n := by
    have e : μ = (μ.num : ℚ) / (μ.den : ℤ) := by exact_mod_cast μ.num_div_den.symm
    have den : (0 : ℚ) < (μ.den : ℤ) := by exact_mod_cast μ.den_pos
    refine ⟨μ.num, μ.den, Rat.num_pos.2 μ0, ?_, e⟩
    rw [e, div_lt_one den] at μ1
    exact_mod_cast μ1
  -- `p = u / k` and `q = v / k`
  obtain ⟨u, v, k, hk, hu, hv⟩ : ∃ u v k : ℤ, 0 < k ∧ p = (u : ℚ) / k ∧ q = (v : ℚ) / k := by
    have hp : (p.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 p.den_nz
    have hq : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 q.den_nz
    refine ⟨p.num * q.den, q.num * p.den, p.den * q.den,
      mul_pos (by exact_mod_cast p.den_pos) (by exact_mod_cast q.den_pos), ?_, ?_⟩
    · push_cast
      rw [mul_div_mul_right _ _ hq, p.num_div_den]
    · push_cast
      rw [mul_comm (p.den : ℚ), mul_div_mul_right _ _ hp, q.num_div_den]
  have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast (hm.trans hmn).ne'
  have hnm : (n : ℚ) - m ≠ 0 := by exact_mod_cast (sub_pos.2 hmn).ne'
  refine ⟨(n - m) * u, (n - m) * k, m * v, m * k, mul_pos (sub_pos.2 hmn) hk, mul_pos hm hk, ?_, ?_,
    ?_⟩
  · push_cast
    rw [hu, mul_div_mul_left _ _ hnm]
  · push_cast
    rw [hv, mul_div_mul_left _ _ hm']
  · rw [hs, e, hu, hv]
    push_cast
    rw [show ((n : ℚ) - m) * k + m * k = n * k by ring]
    field_simp

/-- The claim `m6`. -/
theorem certificate :
    -- no rule for two rational numbers gives `(a + c) / (b + d)` for all ways of writing them
    (¬ ∃ F : ℚ → ℚ → ℚ, ∀ a b c d : ℤ, 0 < b → 0 < d →
      F ((a : ℚ) / b) ((c : ℚ) / d) = ((a + c : ℤ) : ℚ) / ((b + d : ℤ) : ℚ)) ∧
    -- the example: `1/2 = 2/4`, but with `1/3` the results are `2/5` and `3/7`
    ((1 : ℚ) / 2 = 2 / 4 ∧ ((1 : ℚ) + 1) / (2 + 3) = 2 / 5 ∧ ((2 : ℚ) + 1) / (4 + 3) = 3 / 7 ∧
      (2 : ℚ) / 5 ≠ 3 / 7) ∧
    -- the result lies strictly between, for all ways of writing `p` and `q`
    (∀ p q : ℚ, p < q → ∀ a b c d : ℤ, 0 < b → 0 < d → p = (a : ℚ) / b → q = (c : ℚ) / d →
      p < ((a + c : ℤ) : ℚ) / ((b + d : ℤ) : ℚ) ∧ ((a + c : ℤ) : ℚ) / ((b + d : ℤ) : ℚ) < q) ∧
    -- every rational number strictly between is a result
    ∀ p q s : ℚ, p < s → s < q → ∃ a b c d : ℤ, 0 < b ∧ 0 < d ∧ p = (a : ℚ) / b ∧
      q = (c : ℚ) / d ∧ ((a + c : ℤ) : ℚ) / ((b + d : ℤ) : ℚ) = s := by
  refine ⟨?_, by norm_num, ?_, fun p q s => every⟩
  · rintro ⟨F, hF⟩
    have h1 := hF 1 2 1 3 (by norm_num) (by norm_num)
    have h2 := hF 2 4 1 3 (by norm_num) (by norm_num)
    rw [show ((2 : ℤ) : ℚ) / (4 : ℤ) = ((1 : ℤ) : ℚ) / (2 : ℤ) by norm_num, h1] at h2
    norm_num at h2
  · rintro p q h a b c d hb hd rfl rfl
    exact between hb hd h

end Arche.Developments.WhatAMapForgets.Claim6
