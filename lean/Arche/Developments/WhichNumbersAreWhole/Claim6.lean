import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.WhichNumbersAreWhole.Claim6

/-!
Certificate for the claim `m6` of `dev.nt.whole.powers.which-numbers-are-whole`, stated in the
pause on `1/2`.

A finite list of rational numbers is a function `v : Fin r → ℚ`. The list may be empty. An integer
combination of the powers `1, 1/2, 1/4, …` uses finitely many of them, so it is
`c 0 * 1 + c 1 * (1/2) + … + c (n-1) * (1/2)^(n-1)` for some `n` and some integers `c i`.
-/

/-- `q` is a combination of the members of the list `v` with integer coefficients. -/
def OfList {r : ℕ} (v : Fin r → ℚ) (q : ℚ) : Prop := ∃ c : Fin r → ℤ, q = ∑ i, (c i : ℚ) * v i

/-- `q` is a combination of powers of `1/2` with integer coefficients. -/
def OfPowers (q : ℚ) : Prop := ∃ (n : ℕ) (c : ℕ → ℤ), q = ∑ i ∈ Finset.range n, (c i : ℚ) * (1 / 2 : ℚ) ^ i

/-- One denominator is enough for all integer combinations of a finite list. -/
theorem denominator {r : ℕ} (v : Fin r → ℚ) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ q, OfList v q → ∃ z : ℤ, N * q = z := by
  refine ⟨∏ i, (v i).den, Finset.prod_pos fun i _ => (v i).den_pos, ?_⟩
  rintro q ⟨c, rfl⟩
  have h (i : Fin r) : ∃ z : ℤ, ((∏ i, (v i).den : ℕ) : ℚ) * v i = z := by
    obtain ⟨d, hd⟩ := Finset.dvd_prod_of_mem (fun i => (v i).den) (Finset.mem_univ i)
    refine ⟨d * (v i).num, ?_⟩
    rw [hd]
    push_cast
    linear_combination (d : ℚ) * Rat.mul_den_eq_num (v i)
  choose z hz using h
  refine ⟨∑ i, c i * z i, ?_⟩
  push_cast
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [← hz]; push_cast; ring

/-- No finite list has all powers of `1/2` among its integer combinations. -/
theorem not_all {r : ℕ} (v : Fin r → ℚ) : ¬ ∀ k : ℕ, OfList v ((1 / 2) ^ k) := by
  intro h
  obtain ⟨N, hN, hz⟩ := denominator v
  obtain ⟨z, hz⟩ := hz _ (h N)
  have h1 : (N : ℚ) = z * 2 ^ N := by
    rw [← hz, mul_assoc, ← mul_pow]
    norm_num
  have h2 : (N : ℤ) = z * 2 ^ N := by exact_mod_cast h1
  have h3 : (N : ℤ) < 2 ^ N := by exact_mod_cast N.lt_two_pow_self
  have h4 : 0 < z := by
    by_contra! h0
    have : z * 2 ^ N ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h0 (by positivity)
    omega
  nlinarith

/-- The integer combinations of the powers of `1/2` are the fractions `z/2^k`. -/
theorem ofPowers_iff (q : ℚ) : OfPowers q ↔ ∃ (z : ℤ) (k : ℕ), q = z / 2 ^ k := by
  constructor
  · rintro ⟨n, c, rfl⟩
    induction n with
    | zero => exact ⟨0, 0, by simp⟩
    | succ n ih =>
      obtain ⟨z, k, h⟩ := ih
      refine ⟨z * 2 ^ n + c n * 2 ^ k, k + n, ?_⟩
      rw [Finset.sum_range_succ, h, pow_add, one_div, inv_pow]
      push_cast
      field_simp
  · rintro ⟨z, k, rfl⟩
    refine ⟨k + 1, fun i => if i = k then z else 0, ?_⟩
    rw [Finset.sum_eq_single k (fun i _ hi => by simp [hi]) (by simp)]
    simp [div_eq_mul_inv]

/-- The claim `m6`, with the reasons that the text gives. -/
theorem certificate :
    -- for no finite list are all powers of 1/2 integer combinations of the list, while all members
    -- of the list are integer combinations of these powers
    (∀ (r : ℕ) (v : Fin r → ℚ), ¬ ((∀ k : ℕ, OfList v ((1 / 2) ^ k)) ∧ ∀ i, OfPowers (v i))) ∧
    -- the first of the two conditions alone is already impossible
    (∀ (r : ℕ) (v : Fin r → ℚ), ¬ ∀ k : ℕ, OfList v ((1 / 2) ^ k)) ∧
    -- the integer combinations of the powers are the fractions with a power of 2 as denominator
    (∀ q : ℚ, OfPowers q ↔ ∃ (z : ℤ) (k : ℕ), q = z / 2 ^ k) ∧
    -- one denominator is enough for all integer combinations of a finite list
    (∀ (r : ℕ) (v : Fin r → ℚ), ∃ N : ℕ, 1 ≤ N ∧ ∀ q, OfList v q → ∃ z : ℤ, N * q = z) :=
  ⟨fun _ v h => not_all v h.1, fun _ v => not_all v, ofPowers_iff, fun _ v => denominator v⟩

end Arche.Developments.WhichNumbersAreWhole.Claim6
