import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Cast.Field
import Mathlib.NumberTheory.Real.Irrational

set_option autoImplicit false

open Finset Nat

namespace Arche.Developments.TheGenerousBank.Claim5

/-!
Certificate for the claim `m5` of `dev.ana.series.e.the-generous-bank`, stated in the section
"How little is missing" and in the box "Not a fraction".
-/

/-- `s m` is the sum of the terms `1/k!` for `k = 0, ..., m`. -/
noncomputable def s (m : ℕ) : ℝ := ∑ k ∈ range (m + 1), 1 / (k ! : ℝ)

/-- The sum of all `1/k!` is `e`. -/
lemma hasSum_e : HasSum (fun k : ℕ => 1 / (k ! : ℝ)) (Real.exp 1) := by
  have h := NormedSpace.expSeries_div_hasSum_exp (1 : ℝ)
  rw [← Real.exp_eq_exp_ℝ] at h
  simpa using h

/-- What is missing after the term `1/q!` is positive and less than `1/(q! q)`. -/
lemma missing (q : ℕ) (hq : 1 ≤ q) :
    0 < Real.exp 1 - s q ∧ Real.exp 1 - s q < 1 / (q ! : ℝ) * (1 / q) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have sm : Summable fun k : ℕ => 1 / ((k + (q + 1))! : ℝ) :=
    (summable_nat_add_iff (q + 1)).2 hasSum_e.summable
  have e : Real.exp 1 - s q = ∑' k : ℕ, 1 / ((k + (q + 1))! : ℝ) := by
    rw [← hasSum_e.tsum_eq, ← hasSum_e.summable.sum_add_tsum_nat_add (q + 1), s]
    ring
  have g : HasSum (fun k : ℕ => 1 / (q ! : ℝ) * (1 / ((q : ℝ) + 1) ^ (k + 1)))
      (1 / (q ! : ℝ) * (1 / q)) := by
    have h := (hasSum_geometric_of_lt_one (r := 1 / ((q : ℝ) + 1)) (by positivity)
      ((div_lt_one (by positivity)).2 (by linarith))).mul_left (1 / ((q : ℝ) + 1))
    convert h.mul_left (1 / (q ! : ℝ)) using 1
    · ext k
      rw [pow_succ, div_pow, one_pow]
      field_simp
    · congr 1
      have h1 : 1 - 1 / ((q : ℝ) + 1) = q / (q + 1) := by field_simp; ring
      rw [h1, inv_div]
      field_simp
  rw [e]
  refine ⟨sm.tsum_pos (fun k => by positivity) 0 (by positivity), ?_⟩
  rw [← g.tsum_eq]
  refine sm.tsum_lt_tsum (i := 1) (fun k => ?_) ?_ g.summable
  · rw [one_div_mul_one_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have h := Nat.factorial_mul_pow_le_factorial (m := q) (n := k + 1)
    rw [show q + (k + 1) = k + (q + 1) by ring] at h
    exact_mod_cast h
  · rw [one_div_mul_one_div]
    refine one_div_lt_one_div_of_lt (by positivity) ?_
    have h : q ! * (q + 1) ^ (1 + 1) < (1 + (q + 1))! := by
      rw [show 1 + (q + 1) = q + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
      rw [show (q + 1 + 1) * ((q + 1) * q !) = q ! * (q + 1) ^ (1 + 1) + (q + 1) * (q !) by ring]
      exact Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.succ_pos q) (Nat.factorial_pos q))
    exact_mod_cast h

/-- The terms up to `q!/q!` are whole numbers. -/
lemma whole (q : ℕ) : ∃ z : ℤ, (z : ℝ) = (q ! : ℝ) * s q := by
  refine ⟨∑ k ∈ range (q + 1), ((q ! / k ! : ℕ) : ℤ), ?_⟩
  rw [s, mul_sum]
  rw [Int.cast_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [Int.cast_natCast, Nat.cast_div_charZero (Nat.factorial_dvd_factorial (by simpa [Nat.lt_succ_iff] using hk))]
  ring

/-- The claim `m5`. -/
theorem certificate :
    -- for every `q ≥ 1` the first terms, multiplied by `q!`, give a whole number,
    -- and what is left over is more than 0 and less than `1/q`, so less than 1
    (∀ q : ℕ, 1 ≤ q → (∃ z : ℤ, (z : ℝ) = (q ! : ℝ) * s q) ∧
      0 < (q ! : ℝ) * Real.exp 1 - (q ! : ℝ) * s q ∧
      (q ! : ℝ) * Real.exp 1 - (q ! : ℝ) * s q < 1 / q ∧ (1 / q : ℝ) ≤ 1) ∧
    -- if `e` were `p/q`, then `q! e` and so also what is left over would be a whole number
    (∀ (p : ℤ) (q : ℕ), 1 ≤ q → Real.exp 1 = p / q →
      (∃ z : ℤ, (z : ℝ) = (q ! : ℝ) * Real.exp 1) ∧
      ∃ z : ℤ, (z : ℝ) = (q ! : ℝ) * Real.exp 1 - (q ! : ℝ) * s q) ∧
    -- there is no whole number between 0 and 1, so `e` is not a fraction
    (¬ ∃ z : ℤ, (0 : ℝ) < z ∧ (z : ℝ) < 1) ∧
    (∀ (p : ℤ) (q : ℕ), 1 ≤ q → Real.exp 1 ≠ p / q) ∧
    Irrational (Real.exp 1) ∧
    -- and no fraction `a/b` is like that: from `m = b` on the sums, written with the denominator `m!`, are
    -- closer to `e` than any fraction with the denominator `m!` can come to `a/b` without being `a/b`
    (∀ (a : ℤ) (b : ℕ), 1 ≤ b → ∀ m : ℕ, b ≤ m → ∀ u : ℤ, (u : ℝ) / (m ! : ℝ) ≠ a / b →
      0 < Real.exp 1 - s m ∧ Real.exp 1 - s m < |(u : ℝ) / (m ! : ℝ) - a / b|) := by
  have A (q : ℕ) (hq : 1 ≤ q) : (∃ z : ℤ, (z : ℝ) = (q ! : ℝ) * s q) ∧
      0 < (q ! : ℝ) * Real.exp 1 - (q ! : ℝ) * s q ∧
      (q ! : ℝ) * Real.exp 1 - (q ! : ℝ) * s q < 1 / q ∧ (1 / q : ℝ) ≤ 1 := by
    obtain ⟨lo, hi⟩ := missing q hq
    have f : (0 : ℝ) < q ! := by positivity
    rw [← mul_sub]
    refine ⟨whole q, mul_pos f lo, ?_, ?_⟩
    · calc (q ! : ℝ) * (Real.exp 1 - s q) < (q ! : ℝ) * (1 / (q ! : ℝ) * (1 / q)) := by gcongr
        _ = 1 / q := by field_simp
    · exact div_le_one_of_le₀ (by exact_mod_cast hq) (by positivity)
  have B (p : ℤ) (q : ℕ) (hq : 1 ≤ q) (h : Real.exp 1 = p / q) :
      (∃ z : ℤ, (z : ℝ) = (q ! : ℝ) * Real.exp 1) ∧
      ∃ z : ℤ, (z : ℝ) = (q ! : ℝ) * Real.exp 1 - (q ! : ℝ) * s q := by
    have hq' : (q : ℝ) ≠ 0 := by positivity
    have I : ∃ z : ℤ, (z : ℝ) = (q ! : ℝ) * Real.exp 1 := by
      refine ⟨((q - 1)! : ℕ) * p, ?_⟩
      rw [h, ← Nat.mul_factorial_pred (by omega : q ≠ 0)]
      push_cast
      field_simp
    obtain ⟨a, ha⟩ := I
    obtain ⟨b, hb⟩ := whole q
    exact ⟨⟨a, ha⟩, a - b, by rw [← ha, ← hb]; push_cast; rfl⟩
  have C : ¬ ∃ z : ℤ, (0 : ℝ) < z ∧ (z : ℝ) < 1 := by
    rintro ⟨z, h0, h1⟩
    have h0' : 0 < z := by exact_mod_cast h0
    have h1' : z < 1 := by exact_mod_cast h1
    omega
  have D (p : ℤ) (q : ℕ) (hq : 1 ≤ q) : Real.exp 1 ≠ p / q := by
    intro h
    obtain ⟨-, z, hz⟩ := B p q hq h
    obtain ⟨-, lo, hi, le⟩ := A q hq
    exact C ⟨z, hz ▸ lo, hz ▸ hi.trans_le le⟩
  refine ⟨A, B, C, D, ?_, ?_⟩
  · rintro ⟨r, hr⟩
    exact D r.num r.den r.den_pos (by rw [← hr]; exact_mod_cast (Rat.num_div_den r).symm)
  · intro a b hb m hm u hu
    obtain ⟨lo, hi⟩ := missing m (hb.trans hm)
    refine ⟨lo, hi.trans_le ?_⟩
    have b0 : (0 : ℝ) < b := by exact_mod_cast hb
    have f0 : (0 : ℝ) < m ! := by positivity
    have bm : (b : ℝ) ≤ m := by exact_mod_cast hm
    -- the difference is a whole number divided by `m! b`, and this whole number is not `0`
    have e : (u : ℝ) / (m ! : ℝ) - a / b = ((u * b - a * m ! : ℤ) : ℝ) / (m ! * b) := by
      push_cast
      field_simp
    have z : u * b - a * m ! ≠ 0 := by
      intro z
      rw [← sub_ne_zero, e, z] at hu
      simp at hu
    have one : (1 : ℝ) ≤ |((u * b - a * m ! : ℤ) : ℝ)| := by
      exact_mod_cast Int.one_le_abs z
    rw [e, abs_div, abs_of_pos (mul_pos f0 b0), one_div_mul_one_div]
    gcongr

end Arche.Developments.TheGenerousBank.Claim5
